import LeanMachinesExamples.MQueue.MQ1

import LeanMachines.Refinement.Functional.NonDet.Basic

namespace MQueue

open Bounded
open Prioritized
open Clocked

structure MQ2 (α : Type 0) [instDec: DecidableEq α] (ctx : MQContext)
    extends MClocked where
  queue : List (Message α)

@[simp]
def MQ2.messages [DecidableEq α] (mq : MQ2 α ctx) : Finset (Message α) :=
  mq.queue.toFinset

theorem in_queue_in_messages [DecidableEq α] (mq : MQ2 α ctx):
  ∀ msg ∈ mq.queue, msg ∈ mq.messages :=
by
  simp

theorem in_messages_in_queue [DecidableEq α] (mq : MQ2 α ctx):
  ∀ msg ∈ mq.messages, msg ∈ mq.queue :=
by
  simp

@[simp]
def MQ2.lift [DecidableEq α] (mq : MQ2 α ctx) : MQ1 α ctx :=
  {clock := mq.clock, messages := mq.messages}

theorem lift_Messages [DecidableEq α] (mq : MQ2 α ctx):
  mq.lift.messages = mq.messages :=
by
  simp

instance [instDec: DecidableEq α]: Machine MQContext (MQ2 α (instDec:=instDec) ctx) where
  context := ctx
  invariant mq := mq.queue.length ≤ ctx.maxCount
                  ∧ (∀ msg ∈ mq.queue, msg.timestamp < mq.clock)
                  ∧ (∀ msg₁ ∈ mq.queue, ∀ msg₂ ∈ mq.queue, msg₁.timestamp = msg₂.timestamp ↔ msg₁ = msg₂)
                  ∧ (∀ msg ∈ mq.queue, ctx.minPrio ≤ msg.prio ∧ msg.prio ≤ ctx.maxPrio)
                  ∧ mq.queue.Nodup
  default := { queue := [], clock := 0}

theorem MQ2.clock_free [DecidableEq α] (mq : MQ2 α ctx):
  Machine.invariant mq → ∀ x, ∀ p, ⟨⟨x, mq.clock⟩, p⟩ ∉ mq.messages :=
by
  simp only [Machine.invariant, messages, List.mem_toFinset, and_imp]
  intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ x p Hin
  have Hinv₂' := Hinv₂ ⟨⟨x, mq.clock⟩, p⟩ Hin
  simp only [lt_self_iff_false] at Hinv₂' -- contradiction

theorem List_Finset_dedup_prop [DecidableEq α] (xs : List α):
  xs.length = xs.toFinset.card
  → xs = xs.dedup :=
by
  intro Hlen
  induction xs
  case nil =>
    simp
  case cons x xs Hind =>
    simp only [List.length_cons, List.toFinset_cons] at Hlen
    by_cases x ∈ xs
    case pos Hpos =>
      have Hpos' : x ∈ xs.toFinset := by exact List.mem_toFinset.mpr Hpos
      simp only [Hpos', Finset.insert_eq_of_mem] at Hlen
      simp only [Hpos, List.dedup_cons_of_mem]
      have Hineq: xs.toFinset.card ≤ xs.length := by
        exact List.toFinset_card_le xs
      rw [←Hlen] at Hineq
      have Hcontra: ¬ (xs.length + 1 ≤ xs.length) := by
        exact Nat.not_succ_le_self xs.length
      contradiction
    case neg Hneg =>
      simp only [List.mem_toFinset, Hneg, not_false_eq_true, Finset.card_insert_of_notMem,
        Nat.add_right_cancel_iff] at Hlen
      simp only [Hneg, not_false_eq_true, List.dedup_cons_of_notMem, List.cons.injEq, true_and]
      apply Hind
      · exact Hlen

theorem List_Finset_Nodup_prop [DecidableEq α] (xs : List α):
  xs.length = xs.toFinset.card
  → xs.Nodup :=
by
  intro Hlen
  have Hdedup: xs = xs.dedup := by
    exact List_Finset_dedup_prop xs Hlen
  rw [Hdedup]
  exact List.nodup_dedup xs

theorem List_Nodup_extension [DecidableEq α] (xs : List α):
  xs.Nodup → ∀ x ∈ xs, ∀ y ∈ xs.erase x, y ≠ x :=
by
  intro Hnd
  induction xs
  case nil => simp
  case cons z xs Hind =>
    simp only [List.nodup_cons] at Hnd
    obtain ⟨Hz, Hnd⟩ := Hnd
    simp only [Hnd, ne_eq, forall_const] at Hind
    intros x Hx y Hy
    by_cases z = x
    case pos Hpos =>
      simp only [Hpos] at Hz
      simp only [Hpos, List.erase_cons_head] at Hy
      exact ne_of_mem_of_not_mem Hy Hz
    case neg Hneg =>
      simp only [List.mem_cons] at Hx
      simp only [beq_iff_eq, Hneg, not_false_eq_true, List.erase_cons_tail, List.mem_cons] at Hy
      cases Hx
      case inl Heq =>
        simp only [Heq, not_true_eq_false] at Hneg
      case inr Hneq =>
        cases Hy
        case inl Hy =>
          exact ne_of_eq_of_ne Hy Hneg
        case inr Hy =>
          apply Hind <;> assumption

theorem MQ2.nodup_erase [DecidableEq α] (mq : MQ2 α ctx):
  mq.queue.length = mq.messages.card
  → ∀ msg₁ ∈ mq.queue, ∀ msg₂ ∈ mq.queue.erase msg₁, msg₂ ≠ msg₁ :=
by
  intros Hsize
  have Hnd: mq.queue.Nodup := by exact List_Finset_Nodup_prop mq.queue Hsize
  intros msg₁ Hmsg₁ msg₂ Hmsg₂
  exact List_Nodup_extension mq.queue Hnd msg₁ Hmsg₁ msg₂ Hmsg₂

instance [instDec: DecidableEq α] : FRefinement (MQ1 α ctx) (MQ2 α ctx) where
  lift := MQ2.lift
  lift_safe mq := by
    simp only [Machine.invariant, MQ2.lift, MQ2.messages, List.mem_toFinset, and_imp]
    intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅
    constructor
    · have H : mq.queue.toFinset.card ≤ mq.queue.length := by
        exact List.toFinset_card_le mq.queue
      exact Nat.le_trans H Hinv₁
    constructor
    · intros msg Hmsg ; exact Hinv₂ msg Hmsg
    constructor
    · intros msg₁ Hmsg₁ msg₂ Hmsg₂
      exact Hinv₃ msg₁ Hmsg₁ msg₂ Hmsg₂
    · intros msg Hmsg
      exact Hinv₄ msg Hmsg

theorem List_nodup_length_card [DecidableEq α] (xs : List α):
  xs.Nodup → xs.length = xs.toFinset.card :=
by
  intro Hnd
  exact Eq.symm (List.toFinset_card_of_nodup Hnd)

def MQ2.Init [instDec: DecidableEq α] : InitREvent (MQ1 α ctx) (MQ2 α ctx) Unit Unit :=
  newInitREvent'' MQ1.Init.toInitEvent {
    init _ := { queue := [], clock := 0}
    safety _ := by simp only [Machine.invariant, List.length_nil, Nat.zero_le, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.nodup_nil, and_self]
    strengthening _ := by simp only [InitREvent.toInitEvent, MQ1.Init, newInitREvent'',
      newInitREvent, InitREventSpec''.toInitREventSpec, InitEventSpec''.toInitEventSpec,
      InitEventSpec.to_InitEvent]
    simulation _ := by simp only [Refinement.refine, MQ1.Init, newInitREvent'', newInitREvent,
      InitREvent.toInitEvent, InitREventSpec''.toInitREventSpec, InitEventSpec''.toInitEventSpec,
      InitEventSpec.to_InitEvent, FRefinement.lift, lift, messages, List.toFinset_nil]
  }

@[local simp]
def enqueue_guard [DecidableEq α] (mq : MQ2 α ctx) (params : α × Prio) : Prop :=
  mq.queue.length < ctx.maxCount
  ∧ ctx.minPrio ≤ params.2 ∧ params.2 ≤ ctx.maxPrio

theorem enqueue_guard_strength [DecidableEq α] (mq : MQ2 α ctx) (params : α × Prio):
  enqueue_guard mq params → MQ1.Enqueue.guard mq.lift params :=
by
  simp only [enqueue_guard, MQ1.Enqueue, newFREvent', newFREvent, newREvent,
    OrdinaryREvent.toOrdinaryEvent, FREventSpec'.toFREventSpec, EventSpec'.toEventSpec,
    FREventSpec.toREventSpec, EventSpec.to_Event, Finset.union_singleton, MQ2.lift, MQ2.messages,
    and_imp]
  intros Hgrd₁ Hgrd₂ Hgrd₃
  constructor
  · have H : mq.queue.toFinset.card ≤ mq.queue.length := by
      exact List.toFinset_card_le mq.queue
    exact Nat.lt_of_le_of_lt H Hgrd₁
  · exact ⟨Hgrd₂, Hgrd₃⟩
/-
@[local simp]
def enqueue_action [DecidableEq α] (mq : MQ2 α ctx) (params : α × Prio) : MQ2 α ctx :=
  { queue := ⟨⟨params.1, mq.clock⟩, params.2⟩ :: mq.queue,
                  clock := mq.clock + 1 }

theorem enqueue_action_prop [DecidableEq α] (mq : MQ2 α ctx) (params : α × Prio):
  (enqueue_action mq params).lift = ((MQ1.Enqueue.to_Event).action mq.lift params (enqueue_guard mq params) params).2 :=
by
  simp? [MQ1.Enqueue]
  have Hre : mq.queue.toFinset = mq.messages := by
    exact rfl
  rw [Hre, ←lift_Messages]
  simp? [Finset.insert_eq, Finset.union_comm]
-/

def MQ2.Enqueue [DecidableEq α]: OrdinaryREvent (MQ1 α ctx) (MQ2 α ctx) (α × Prio) Unit :=
  newFREvent' MQ1.Enqueue.toOrdinaryEvent {
    guard := fun mq (x, px) => mq.queue.length < ctx.maxCount
                               ∧ ctx.minPrio ≤ px ∧ px ≤ ctx.maxPrio

    action := fun mq (x, px) _ =>
                { queue := ⟨⟨x, mq.clock⟩, px⟩ :: mq.queue,
                  clock := mq.clock + 1 }

    safety := fun mq (x, px) => by
      intro Hinv
      have Hclk := MQ2.clock_free mq Hinv
      revert Hinv
      simp only [Machine.invariant, List.length_cons, List.mem_cons, forall_eq_or_imp, true_and,
        List.nodup_cons, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hgrd₁ Hgrd₂ Hgrd₃
      constructor
      · exact Hgrd₁
      constructor
      constructor
      · refine Clock_LT mq.clock (mq.clock + 1) ?_
        exact Nat.lt_add_one mq.clock.val
      · intros msg Hmsg
        have Hinv₂' := Hinv₂ msg Hmsg
        refine Clock_LT msg.timestamp (mq.clock + 1) ?_
        apply Clock_LT_conv at Hinv₂'
        exact Nat.lt_succ_of_lt (Hinv₂ msg Hmsg)
      constructor
      constructor
      · intros msg Hmsg
        constructor
        · intro Hclk
          rw [Hclk]
          exact
            (Message.timestamp_ax { payload := x, timestamp := msg.timestamp, prio := px } msg).mpr
              rfl
        · intro Hmsg'
          simp only [← Hmsg']
      · intros msg Hmsg
        constructor
        · constructor
          · intro Hclk
            exact
              (Message.timestamp_ax msg { payload := x, timestamp := mq.clock, prio := px }).mpr
                Hclk
          · intro Hmsg'
            simp only [Hmsg']
        · intros msg' Hmsg'
          exact Hinv₃ msg Hmsg msg' Hmsg'
      constructor
      constructor
      · exact ⟨Hgrd₂, Hgrd₃⟩
      · intros msg Hmsg
        exact Hinv₄ msg Hmsg
      · simp only [Hinv₅, and_true]
        intro Hcontra
        have Hinv₂' := Hinv₂ { payload := x, timestamp := mq.clock, prio := px } Hcontra
        simp only [lt_self_iff_false] at Hinv₂'

    lift_in := fun (x, px) => (x, px)

    strengthening := fun mq (x, px) => by
      simp only [Machine.invariant, OrdinaryREvent.toOrdinaryEvent, MQ1.Enqueue, newFREvent',
        newFREvent, newREvent, FREventSpec'.toFREventSpec, EventSpec'.toEventSpec,
        FREventSpec.toREventSpec, EventSpec.to_Event, Finset.union_singleton, FRefinement.lift,
        lift, messages, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hgrd₁ Hgrd₂ Hgrd₃
      constructor
      · have H : mq.queue.toFinset.card ≤ mq.queue.length := by
          exact List.toFinset_card_le mq.queue
        exact Nat.lt_of_le_of_lt H Hgrd₁
      · exact ⟨Hgrd₂, Hgrd₃⟩

    simulation := fun mq (x, px) => by
      simp only [Machine.invariant, OrdinaryREvent.toOrdinaryEvent, forall_and_index]
      intro Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hgrd₁ Hgrd₂ Hgrd₃
      simp only [FRefinement.lift, lift, messages, MQ1.Enqueue, newFREvent', newFREvent, newREvent,
        OrdinaryREvent.toOrdinaryEvent, FREventSpec'.toFREventSpec, EventSpec'.toEventSpec,
        FREventSpec.toREventSpec, EventSpec.to_Event, Finset.union_singleton, List.toFinset_cons]
  }

def MQ2.priorities [DecidableEq α] (mq : MQ2 α ctx) : Finset Prio :=
  mq.queue.foldl (fun ps msg => ps ∪ {msg.prio}) ∅

theorem List_Finset_foldl_init [DecidableEq α] (xs: List α):
  ∀ s : Finset α, List.foldl (fun t e => t ∪ {e}) s xs = s ∪ (List.foldl (fun t e => t ∪ {e}) ∅ xs) :=
by
  induction xs
  case nil => simp
  case cons x xs Hind =>
    intro s
    simp only [List.foldl_cons, Finset.empty_union]
    rw[Hind]
    rw[Finset.union_assoc]
    rw[←Hind]


theorem List_Finset_foldl_map_init [DecidableEq α] [DecidableEq β] (xs: List α) (f : α → β):
  ∀ s : Finset β, List.foldl (fun t e => t ∪ {f e}) s xs = s ∪ (List.foldl (fun t e => t ∪ {f e}) ∅ xs) :=
by
  induction xs
  case nil => simp
  case cons x xs Hind =>
    intro s
    simp only [List.foldl_cons, Finset.empty_union]
    rw [Hind]
    rw [@Finset.union_assoc]
    rw [← Hind]

theorem lift_Prios [DecidableEq α] (mq : MQ2 α ctx):
  mq.lift.priorities = mq.priorities :=
by
  simp only [MQ1.priorities, MQ2.lift, MQ2.messages, MQ2.priorities, Finset.union_singleton]
  induction mq.queue
  case nil => simp
  case cons msg queue Hind =>
    simp only [List.toFinset_cons, Finset.fold_insert_idem, Finset.singleton_union, List.foldl_cons,
      insert_empty_eq]
    have h := List_Finset_foldl_map_init (α := Message α) (β := Finset Prio) queue

    rw [Hind]
    simp only [← Finset.singleton_union]
    conv => lhs ; rhs ; simp only [Finset.union_comm]
    rw [← @List_Finset_foldl_map_init]
    simp only [Finset.union_singleton, Finset.singleton_union]

theorem MQ2_prios_in [DecidableEq α] (mq : MQ2 α ctx):
  ∀ msg ∈ mq.messages, msg.prio ∈ mq.priorities :=
by
  have H := MQ1_prios_in mq.lift
  rw [lift_Messages,lift_Prios] at H
  exact H

def MQ2.maxPrio [DecidableEq α] (mq : MQ2 α ctx) : Prio :=
  mq.lift.maxPrio

theorem MQ2.maxPrio_max [DecidableEq α] (mq : MQ2 α ctx) :
  ∀ msg ∈ mq.queue, msg.prio ≤ mq.maxPrio :=
by
  intros msg Hmsg
  have Hmsg' : msg ∈ mq.messages := by exact in_queue_in_messages mq msg Hmsg
  rw [←lift_Messages] at Hmsg'
  apply MQ1.maxPrio_max ; assumption

theorem MQ2.maxPrio_in [DecidableEq α] (mq : MQ2 α ctx):
  Finset.Nonempty mq.priorities
  → mq.maxPrio ∈ mq.priorities :=
by
  rw [← @lift_Prios]
  apply MQ1.maxPrio_in

theorem MQ2.msgEx [DecidableEq α] (mq : MQ2 α ctx):
  ∀ prio ∈ mq.priorities, ∃ msg ∈ mq.messages, msg.prio = prio :=
by
  rw [← @lift_Prios, ← @lift_Messages]
  apply MQ1.msgEx mq.lift

theorem MQ2.maxElemEx [DecidableEq α] (mq : MQ2 α ctx):
  mq.queue ≠ []
  → ∃ msg ∈ mq.queue, msg.prio = mq.maxPrio :=
by
  intro Hne
  have Hne' : Finset.Nonempty mq.messages := by
    simp
    exact Hne
  have Hlift := MQ1.maxElemEx mq.lift
  rw [lift_Messages] at Hlift
  have Hlift' := Hlift Hne'
  obtain ⟨msg, Hmsg, Hprio⟩ := Hlift'
  exists msg
  constructor
  · exact in_messages_in_queue mq msg Hmsg
  · exact Hprio

theorem Finset_sdiff_new_elem [DecidableEq α] (x x' : α) (s : Finset α):
  x ≠ x' → x' ∈ s \ {x} → x' ∈ s :=
by
  intros Hneq Hx'
  by_cases x' ∈ s
  case pos Hpos =>
    exact Hpos
  case neg Hneg =>
    have Hcontra: x' ∉ s \ {x} := by
      exact Finset.notMem_sdiff_of_notMem_left Hneg
    contradiction

theorem Finset_sdiff_elem [DecidableEq α] (x x' : α) (s : Finset α):
  x' ∈ s → x' ∉ s \ {x} → x' = x :=
by
  intros Hx'₁ Hx'₂
  by_cases x' = x
  case pos Hpos =>
    exact Hpos
  case neg Hneg =>
    have Hcontra: x' ∈ s \ {x} := by
      simp only [Finset.mem_sdiff, Hx'₁, Finset.mem_singleton, Hneg, not_false_eq_true, and_self]
    contradiction

theorem Finset_sdiff_neq [DecidableEq α] (x x' : α) (s : Finset α):
  x' ∈ s \ {x} → x' ≠ x :=
by
  intros Hx' Hneq
  simp only [Hneq, Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false, and_false] at Hx'

theorem List_erase_in_prop [DecidableEq α] (xs : List α) (y : α):
  ∀ x ∈ xs, x ∉ (xs.erase y) → x = y :=
by
  induction xs
  case nil => simp
  case cons z xs Hind =>
    simp
    constructor
    · intro Hz
      simp only [List.erase_cons, beq_iff_eq] at Hz
      by_cases z = y
      case pos Hpos =>
        assumption
      case neg Hneg =>
        simp only [Hneg, ↓reduceIte, List.mem_cons, ne_eq, not_false_eq_true, List.mem_erase_of_ne,
          true_or, not_true_eq_false] at Hz
    · intros a Ha Ha'
      apply Hind
      · assumption
      · simp only [List.erase_cons, beq_iff_eq] at Ha'
        by_cases z = y
        case pos Hpos =>
          simp only [Hpos, ↓reduceIte] at Ha'
          contradiction
        case neg Hneg =>
          simp only [Hneg, ↓reduceIte, List.mem_cons, not_or] at Ha'
          simp only [Ha', not_false_eq_true]

theorem List_nodup_erase_diff_prop [DecidableEq α] (xs : List α) (y : α):
  xs.Nodup → x ∈ (xs.erase y) → x ≠ y :=
by
  intro Hnd Hx Heq
  rw [←Heq] at Hx
  have Hcontra: x ∉ xs.erase x := by
    exact List.Nodup.not_mem_erase Hnd
  contradiction

theorem List_erase_mem [DecidableEq α] (xs : List α) (y : α):
  ∀ x ∈ xs.erase y, x ≠ y → x ∈ xs :=
by
  intros x Hx Hxy
  exact (List.mem_erase_of_ne Hxy).mp Hx

theorem Finset_sdiff_singleton_eq_self.{u_1} {α : Type u_1} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∉ s):
  s \ {a} = s :=
by
  simp only [sdiff_eq_left, Finset.disjoint_singleton_right, ha, not_false_eq_true]

theorem List_erase_Finset_Nodup [DecidableEq α] (xs : List α) (y : α):
  xs.Nodup → (xs.erase y).toFinset = xs.toFinset \ {y} :=
by
  induction xs
  case nil =>
    simp
  case cons x xs Hind =>
    simp only [List.nodup_cons, List.erase_cons, beq_iff_eq, List.toFinset_cons, and_imp]
    intros Hx Hnd
    split
    case isTrue Heq =>
      rw [←Heq]
      rw [←Heq] at Hind
      rw [Finset.insert_sdiff_of_mem xs.toFinset (List.Mem.head [])]
      have Hx' : x ∉ xs.toFinset := by
        rw [@List.mem_toFinset]
        exact Hx
      exact Eq.symm (Finset_sdiff_singleton_eq_self Hx')
    case isFalse Hneq =>
      simp only [List.toFinset_cons]
      rw [Hind Hnd]
      refine Eq.symm (Finset.insert_sdiff_of_notMem xs.toFinset ?_)
      simp only [Finset.mem_singleton]
      assumption


theorem List_sub_Nodup [DecidableEq α] (xs ys : List α):
  ys.Nodup
  → xs.Sublist ys
  → xs.Nodup :=
by
  intros Hns Hsub
  exact List.Sublist.nodup Hsub Hns


def MQ2.Dequeue [DecidableEq α] : OrdinaryRNDEvent (MQ1 α ctx) (MQ2 α ctx) Unit (α × Prio) :=
  newFRNDEvent MQ1.Dequeue.toOrdinaryNDEvent {
    lift_in := id
    lift_out := id
    guard (mq : MQ2 α ctx) _ := mq.queue ≠ []
    effect := fun mq _ _ ((y, py), mq') =>
                ∃ msg ∈ mq.queue, y = msg.payload ∧ py = msg.prio
                                     ∧ mq'.queue = mq.queue.erase msg
                                     ∧ mq'.clock = mq.clock
                                     ∧ ∀ msg' ∈ mq.queue, msg' ≠ msg → msg'.prio ≤ msg.prio

    safety mq _ := by
      simp only [Machine.invariant, ne_eq, forall_exists_index, and_imp, Prod.forall]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hgrd y py mq' msg Hmsg Hy Hpy Hmq' Hclk Hprio

      have HmsgLemma : ∀ msg' ∈ mq.queue, msg' ∉ mq'.queue → msg' = msg := by
        rw [Hmq']
        apply List_erase_in_prop

      have HmsgLemma₂ : ∀ msg' ∈ mq'.queue, msg' ≠ msg := by
        rw [Hmq']
        intros msg' Hmsg'
        exact List_Nodup_extension mq.queue Hinv₅ msg Hmsg msg' Hmsg'

      have HmsgLemma₃ : ∀ msg' ∈ mq'.queue, msg' ≠ msg → msg' ∈ mq.queue := by
        rw [Hmq']
        intros msg' Hmsg' Hneq
        exact List_erase_mem mq.queue msg msg' Hmsg' Hneq

      constructor
      · simp only [Hmq']
        rw [@List.length_erase]
        simp only [Hmsg, ↓reduceIte, Nat.sub_le_iff_le_add]
        exact Nat.le_add_right_of_le Hinv₁
      constructor
      · intros msg' Hmsg'
        have Hneq: msg' ≠ msg := by
          exact HmsgLemma₂ msg' Hmsg'
        have Hmsg'' : msg' ∈ mq.queue := by
          exact HmsgLemma₃ msg' Hmsg' (HmsgLemma₂ msg' Hmsg')
        rw [Hclk]
        exact Hinv₂ msg' Hmsg''
      constructor
      · intros msg₁ Hmsg₁ msg₂ Hmsg₂
        apply Hinv₃
        · exact HmsgLemma₃ msg₁ Hmsg₁ (HmsgLemma₂ msg₁ Hmsg₁)
        · exact HmsgLemma₃ msg₂ Hmsg₂ (HmsgLemma₂ msg₂ Hmsg₂)
      constructor
      · intros msg' Hmsg'
        by_cases msg' ∈ mq.queue
        case pos Hpos =>
          exact Hinv₄ msg' (HmsgLemma₃ msg' Hmsg' (HmsgLemma₂ msg' Hmsg'))
        case neg Hneg =>
          have Heq : msg' = msg := by exact False.elim (Hneg (HmsgLemma₃ msg' Hmsg' (HmsgLemma₂ msg' Hmsg')))
          exact Hinv₄ msg' (HmsgLemma₃ msg' Hmsg' (HmsgLemma₂ msg' Hmsg'))
      · rw [Hmq']
        exact List.Nodup.erase msg Hinv₅

    feasibility mq x := by
      intro Hinv
      simp
      intro Hnempty
      have Hainv := FRefinement.lift_safe (AM:=MQ1 α ctx) (M:=MQ2 α ctx) mq Hinv
      have Hafeqs_ := MQ1.Dequeue.po.feasibility (m:=mq.lift) () Hainv
      simp only [FRefinement.lift, lift, messages, MQ1.Dequeue, newRNDEvent,
        OrdinaryRNDEvent.toOrdinaryNDEvent, ne_eq, NDEventSpec.to_NDEvent,
        List.toFinset_eq_empty_iff, List.mem_toFinset, ↓existsAndEq, true_and, Prod.exists] at *
      obtain ⟨msg,Hmsg,Hfeas⟩ := Hafeqs_ Hnempty
      exists {mq with queue := mq.queue.erase msg}
      exists msg


    strengthening mq _ := by
      simp only [Machine.invariant, ne_eq, OrdinaryRNDEvent.toOrdinaryNDEvent, MQ1.Dequeue,
        newRNDEvent, NDEventSpec.to_NDEvent, FRefinement.lift, lift, messages, id_eq,
        List.toFinset_eq_empty_iff, imp_self, implies_true]

    simulation mq _ := by
      simp only [Machine.invariant, ne_eq, OrdinaryRNDEvent.toOrdinaryNDEvent, MQ1.Dequeue,
        newRNDEvent, NDEventSpec.to_NDEvent, FRefinement.lift, lift, messages, id_eq,
        List.mem_toFinset, MQ1.mk.injEq, forall_exists_index, and_imp, Prod.forall]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hgrd y py mq' msg Hmsg Hy Hpy Hmq' Hclk Hprio
      simp only [Hmq']
      exists msg
      simp only [Hmsg, Hy, Hpy, true_and]
      constructor
      · constructor
        ·
          have ⟨mclk',_⟩ := mq'
          have ⟨mclk,_ ⟩ := mq
          simp
          simp only at Hclk
          cases mclk'
          case mk clk' =>
            cases mclk
            case mk clk =>
              simp only at Hclk
              rw[Hclk]
        · exact List_erase_Finset_Nodup mq.queue msg Hinv₅
      · intros msg Hmsg Hneq
        exact Hprio msg Hmsg Hneq

  }

def MQ2.minPrio [DecidableEq α] (mq : MQ2 α ctx) : Prio :=
  mq.lift.minPrio

theorem MQ2.minPrio_min [DecidableEq α] (mq : MQ2 α ctx) :
  ∀ msg ∈ mq.queue, mq.minPrio ≤ msg.prio :=
by
  intros msg Hmsg
  have Hmsg' : msg ∈ mq.messages := by exact in_queue_in_messages mq msg Hmsg
  rw [←lift_Messages] at Hmsg'
  apply MQ1.minPrio_min ; assumption

theorem MQ2.minPrio_in [DecidableEq α] (mq : MQ2 α ctx):
  Finset.Nonempty mq.priorities
  → mq.minPrio ∈ mq.priorities ∪ {mq.maxPrio} :=
by
  rw [← @lift_Prios]
  unfold MQ2.maxPrio
  intro Hne
  apply MQ1.minPrio_in

theorem MQ2.minElemEx [DecidableEq α] (mq : MQ2 α ctx):
  mq.queue ≠ []
  → ∃ msg ∈ mq.queue, msg.prio = mq.minPrio :=
by
  intro Hne
  have Hne' : Finset.Nonempty mq.messages := by
    simp
    exact Hne
  have Hne'': mq.priorities.Nonempty := by
    rw [← @lift_Prios]
    exact MQ1.Nonempty mq.lift Hne'
  have Hct := MQ2.minPrio_in mq Hne''
  simp only [Finset.union_singleton, Finset.mem_insert] at Hct
  cases Hct
  case inr Hct =>
    have Hex := MQ2.msgEx mq mq.minPrio Hct
    obtain ⟨msg, Hmsg₁, Hmsg₂⟩ := Hex
    exists msg
    constructor
    · exact in_messages_in_queue mq msg Hmsg₁
    · exact Hmsg₂

  case inl Hct =>
    rw [Hct]
    exact maxElemEx mq Hne

@[simp]
def List_Submset (xs ys : List α) := Multiset.ofList xs ≤ Multiset.ofList ys

theorem List_MSet_subList (xs ys : List α):
  xs.Sublist ys → List_Submset xs ys :=
by
  intro Hsubl
  induction xs
  case nil =>
    simp only [List_Submset, Multiset.coe_nil]
    apply Multiset.zero_le
  case cons x xs Hind =>
    simp only [List_Submset, Multiset.coe_le] at *
    exact List.Sublist.subperm Hsubl

theorem List_Perm_in_left (xs ys : List α) (x : α):
  xs.Perm ys
  → x ∈ ys
  → x ∈ xs :=
by
  intros H₁ H₂
  exact (List.Perm.mem_iff (id (List.Perm.symm H₁))).mp H₂

theorem List_subSet_subMSet (xs ys : List α):
  List_Submset xs ys
  → List.Subset xs ys :=
by
  induction xs
  case nil =>
    intros Hm
    simp only [List_Submset, Multiset.coe_nil] at Hm
    cases ys
    case nil =>
      exact fun ⦃a⦄ a => a
    case cons y ys =>
      simp only [List.Subset, List.not_mem_nil, List.mem_cons, IsEmpty.forall_iff, implies_true]
  case cons x xs Hind =>
    simp only [List_Submset, Multiset.coe_le, List.Subset, List.mem_cons, forall_eq_or_imp] at *
    simp only [List.Subperm, forall_exists_index, and_imp] at *
    intros zs Hzs₁ Hzs₂
    have H₁: x ∈ zs := by
      rw [@List.perm_comm] at Hzs₁
      have H₁ : x ∈ x :: xs :=
      by
        exact List.mem_cons_self
      exact (List.Perm.mem_iff Hzs₁).mp H₁
    constructor
    case left => exact List.Sublist.mem H₁ Hzs₂
    case right =>
      intros y Hy
      have Hx : x ∈ ys := by exact List.Sublist.mem H₁ Hzs₂
      by_cases x = y
      case pos Heq =>
        rw [Heq] at Hx
        exact Hx
      case neg Hneq =>
        by_cases y ∈ zs
        case pos Hpos =>
          exact List.Sublist.mem Hpos Hzs₂
        case neg Hneg =>
          have H₁ : y ∈ x :: xs := by
            exact List.mem_cons_of_mem x Hy
          have H₂ : y ∈ zs := by
            exact List_Perm_in_left zs (x :: xs) y Hzs₁ H₁
          contradiction


-- Question: is it possible to use another argument
-- than the count of elements ?
-- (corollary : is [DecidableEq α] necessary ?)
theorem List_Subperm_nodup [DecidableEq α] (xs ys : List α):
  xs.Nodup → ys.Subperm xs
  → ys.Nodup :=
by
  intros Hnx Hsub
  have Hones' : ∀ x, xs.count x ≤ 1 := by
    apply List.nodup_iff_count_le_one (l:=xs).1
    exact Hnx

  have Hinf := List.Subperm.count_le (l₁:=ys) (l₂:=xs) Hsub
  have Hinf' := List.nodup_iff_count_le_one (l:=ys).2
  apply Hinf'
  intro y
  have Hy₁ : List.count y xs ≤ 1 := by
    exact Hones' y
  have Hy₂ : List.count y ys ≤ List.count y xs := by
    exact Hinf y
  apply le_trans (b:=List.count y xs) <;> assumption


def MQ2.Discard [DecidableEq α] : OrdinaryRNDEvent (MQ1 α ctx) (MQ2 α ctx) Unit (Finset (Message α)) :=
  newFRNDEvent MQ1.Discard.toOrdinaryNDEvent {
    lift_in := id
    lift_out := id

    guard mq _ := mq.messages ≠ ∅
    effect := fun mq _ _ (y, mq') =>
                mq'.clock = mq.clock
                ∧  (∃ ms : Finset (Message α),
                     ms ⊆ mq.messages ∧ ms ≠ ∅
                     ∧ mq'.messages = mq.messages \ ms
                     ∧ List_Submset mq'.queue mq.queue
                     ∧ (∀ msg₁ ∈ ms, ∀ msg₂ ∈ mq'.messages, msg₁.prio ≤ msg₂.prio)
                     ∧ y = ms)

    safety := fun mq _ => by
      simp only [Machine.invariant, messages, ne_eq, List.toFinset_eq_empty_iff, ↓existsAndEq,
        List_Submset, Multiset.coe_le, List.mem_toFinset, and_true, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hgrd ms mq' Hclk Hms₁ Hms₂ Hmq' Hsub Hprio

      constructor
      · have Hlen: mq'.queue.length ≤ mq.queue.length := by
          exact List.Subperm.length_le Hsub
        apply le_trans (b:=mq.queue.length) <;> assumption
      constructor
      · intros msg Hmsg₁
        have Hmsg₂: msg ∈ mq.queue := by
          apply List.Subperm.subset Hsub Hmsg₁
        rw [Hclk]
        exact Hinv₂ msg Hmsg₂
      constructor
      · intros msg₁ Hmsg₁ msg₂ Hmsg₂
        apply Hinv₃
        · apply List.Subperm.subset Hsub Hmsg₁
        · apply List.Subperm.subset Hsub Hmsg₂
      constructor
      · intros msg Hmsg
        apply Hinv₄
        · apply List.Subperm.subset Hsub Hmsg
      · exact List_Subperm_nodup mq.queue mq'.queue Hinv₅ Hsub

    feasibility := fun mq _ => by
      simp only [Machine.invariant, messages, ne_eq, List.toFinset_eq_empty_iff, ↓existsAndEq,
        List_Submset, Multiset.coe_le, List.mem_toFinset, and_true, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hgrd
      have Hne : mq.messages ≠ ∅ := by
        simp only [messages, ne_eq, List.toFinset_eq_empty_iff, Hgrd, not_false_eq_true]
      have Hex: ∃ msg ∈ mq.queue, msg.prio = MQ2.minPrio mq := by
        apply MQ2.minElemEx
        exact Hgrd
      obtain ⟨msg, Hmsg⟩ := Hex
      exists {msg}
      exists {clock:=mq.clock, queue := mq.queue.erase msg}
      simp
      simp only [Hmsg, true_and]
      constructor
      · exact List_erase_Finset_Nodup mq.queue msg Hinv₅
      constructor
      · exact List.erase_subperm msg mq.queue
      · intros msg₂ Hmsg₂
        have Hmsg₂' : msg₂ ∈ mq.queue := by
          exact List.mem_of_mem_erase Hmsg₂
        exact minPrio_min mq msg₂ Hmsg₂'

    strengthening := fun mq _ => by
      simp only [Machine.invariant, messages, ne_eq, List.toFinset_eq_empty_iff,
        OrdinaryRNDEvent.toOrdinaryNDEvent, id_eq, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hgrd
      simp only [MQ1.Discard, newRNDEvent, OrdinaryRNDEvent.toOrdinaryNDEvent, ne_eq,
        NDEventSpec.to_NDEvent, ↓existsAndEq, and_true, FRefinement.lift, lift, messages,
        List.toFinset_eq_empty_iff]
      assumption

    simulation := fun mq _ => by
      simp only [Machine.invariant, messages, ne_eq, List.toFinset_eq_empty_iff, ↓existsAndEq,
        List_Submset, Multiset.coe_le, List.mem_toFinset, and_true,
        OrdinaryRNDEvent.toOrdinaryNDEvent, MQ1.Discard, newRNDEvent, NDEventSpec.to_NDEvent,
        FRefinement.lift, lift, id_eq, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hgrd ms mq' Hclk Hms₁ Hms₂ Hmq' Hsub Hprio
      constructor
      · assumption
      · constructor
        · exact Hms₁
        · apply And.intro Hms₂ (And.intro Hmq' Hprio)
  }


end MQueue
