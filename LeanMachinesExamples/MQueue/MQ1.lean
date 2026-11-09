import Mathlib.Data.Finset.Max

import LeanMachinesExamples.MQueue.Bounded
import LeanMachinesExamples.MQueue.Prioritized
import LeanMachinesExamples.MQueue.Clocked
import LeanMachinesExamples.MQueue.MQ0

import LeanMachines.Refinement.Functional.Basic
import LeanMachines.Refinement.Functional.Concrete

import LeanMachines.Refinement.Strong.Basic

namespace MQueue

open Bounded
open Prioritized
open Clocked

structure MQContext extends BoundedCtx, PrioCtx

structure Message (α : Type 0) [instDec: DecidableEq α] extends Message0 α where
  prio : Prio
deriving Repr

instance [instDec: DecidableEq α] (m₁ m₂ : @Message α instDec): Decidable (m₁ = m₂) :=
  by cases m₁ ; cases m₂
     simp only [Message.mk.injEq]
     exact instDecidableAnd

--instance [DecidableEq α]: LT (Message α) where
--  lt m₁ m₂ := (m₁.prio < m₂.prio) ∨ (m₁.prio = m₂.prio ∧ m₁.timestamp < m₂.timestamp)

@[ext]
structure MQ1 (α : Type 0) [instDec: DecidableEq α] (ctx : MQContext)
    extends MClocked where
  messages : Finset (Message α)

-- We axiomatize the fact that messages in MQ1 are forming
-- a set wrt. their timestamp
axiom Message0.timestamp_ax {α} [instDec: DecidableEq α]:
  ∀ msg₁ msg₂ : Message0 α, msg₁ = msg₂ ↔ msg₁.timestamp = msg₂.timestamp

axiom Message.timestamp_ax {α} [instDec: DecidableEq α]:
  ∀ msg₁ msg₂ : Message α, msg₁ = msg₂ ↔ msg₁.timestamp = msg₂.timestamp

/- the axiom seems ok
theorem bad {α : Type} [instDec: DecidableEq α] (msg₁ msg₂ : Message α):
  true = false :=
  by
    have Hax := Message.timestamp_ax (α:=α) (instDec:=instDec) msg₁ msg₂
    cases msg₁
    case mk m₁ p₁ =>
    cases msg₂
    case mk m₂ p₂ =>
      simp at Hax
      cases m₁
      case mk d₁ r₁ =>
      cases m₂
      case mk d₂ r₂ =>
        simp at *
        -- don't see how to prove False
-/

def liftMessage [DecidableEq α]:
    Function.Embedding (Message α) (Message0 α) :=
  {
    toFun := Message.toMessage0
    inj' := by simp only [Function.Injective]
               intros msg₁ msg₂
               rw [@Message0.ext_iff]
               simp only [Message.timestamp_ax, and_imp, imp_self, implies_true]
  }

def liftMessages [DecidableEq α]
  (ms : Finset (Message α)) : Finset (Message0 α) :=
  Finset.map liftMessage ms

theorem liftMessages_in [DecidableEq α] (ms : Finset (Message α)):
  ∀ msg ∈ ms, (liftMessage msg) ∈ liftMessages ms :=
by
  simp only [liftMessages, liftMessage, Function.Embedding.coeFn_mk, Finset.mem_map_mk, imp_self,
    implies_true]
  -- intros msg Hmsg
  -- exists msg

@[simp]
def MQ1.lift [DecidableEq α] (mq : MQ1 α ctx) : MQ0 α ctx.toBoundedCtx :=
  {clock := mq.clock, messages := liftMessages mq.messages}

theorem MQ1.lift_in [DecidableEq α] (mq : MQ1 α ctx):
  ∀ msg ∈ mq.messages, (liftMessage msg) ∈ mq.lift.messages :=
by
  intros msg Hmsg
  apply liftMessages_in
  · exact Hmsg

instance [instDec: DecidableEq α]: Machine MQContext (MQ1 α (instDec:=instDec) ctx) where
  context := ctx
  invariant mq := mq.messages.card ≤ ctx.maxCount
                  ∧ (∀ msg ∈ mq.messages, msg.timestamp < mq.clock)
                  ∧ (∀ msg₁ ∈ mq.messages, ∀ msg₂ ∈ mq.messages, msg₁.timestamp = msg₂.timestamp ↔ msg₁ = msg₂)
                  ∧ (∀ msg ∈ mq.messages, ctx.minPrio ≤ msg.prio ∧ msg.prio ≤ ctx.maxPrio)
  default := { messages := ∅, clock := 0}

theorem MQ1.clock_free [DecidableEq α] (mq : MQ1 α ctx):
  Machine.invariant mq → ∀ x, ∀ p, ⟨⟨x, mq.clock⟩, p⟩ ∉ mq.messages :=
by
  simp only [Machine.invariant, and_imp]
  intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ x p Hin
  have Hinv₂' := Hinv₂ ⟨⟨x, mq.clock⟩, p⟩ Hin
  simp only [lt_self_iff_false] at Hinv₂' -- contradiction

instance [instDec: DecidableEq α] : FRefinement (MQ0 α ctx.toBoundedCtx) (MQ1 α ctx) where
  lift := MQ1.lift
  lift_safe mq := by
    simp only [Machine.invariant, MQ1.lift, liftMessages, Finset.card_map, Finset.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, EmbeddingLike.apply_eq_iff_eq]
    intros Hinv₁ Hinv₂ Hinv₃ Hinv₄
    constructor
    · exact Hinv₁
    constructor
    · intros msg Hmsg ; exact Hinv₂ msg Hmsg
    · intros msg₁ Hmsg₁ msg₂ Hmsg₂ Hts
      simp only [liftMessage, Function.Embedding.coeFn_mk] at Hts
      -- we could directly use the timestamp axiom
      -- but the less we rely on an axiom, the better
      -- exact (Message.timestamp_ax msg₁ msg₂).mpr Hts
      apply (Hinv₃ msg₁ Hmsg₁ msg₂ Hmsg₂).1
      · exact Hts

def injectPrio [DecidableEq α] (msg0 : Message0 α) : Message α :=
  { msg0 with prio := default }

-- We can abstract from priorities when comparing messages
theorem injectPrio_abs [DecidableEq α] (msg : Message α):
  injectPrio msg.toMessage0 = msg :=
by
  have Hts: (injectPrio msg.toMessage0).timestamp = msg.timestamp := by
    exact rfl
  exact (Message.timestamp_ax (injectPrio msg.toMessage0) msg).mpr Hts

def unliftMessage [DecidableEq α]: Message0 α ↪ Message α :=
  { toFun := injectPrio
    inj' := by simp only [Function.Injective, injectPrio, Message.mk.injEq, and_true, imp_self,
      implies_true]
  }

def unliftMessages [DecidableEq α] (msg0s : Finset (Message0 α)) : Finset (Message α) :=
  msg0s.map unliftMessage

theorem unliftMessages_sdiff [DecidableEq α] (ms1 ms2 : Finset (Message0 α)):
  Disjoint ms1 ms2
  → unliftMessages (ms1 \ ms2) = (unliftMessages ms1) \ (unliftMessages ms2) :=
by
  intro Hdisj
  rw [@Finset.Subset.antisymm_iff]
  constructor
  case left =>
    simp only [unliftMessages]
    rw [@Finset.subset_sdiff]
    constructor
    case left =>
      refine Finset.map_subset_map.mpr ?_
      exact Finset.sdiff_subset
    case right =>
      refine (Finset.disjoint_map unliftMessage).mpr ?_
      exact Finset.sdiff_disjoint
  case right =>
    simp only [unliftMessages, sdiff_le_iff, Finset.sup_eq_union']
    refine Finset.subset_iff.mpr ?_
    intros msg Hmsg
    rw [Finset.sdiff_eq_self_of_disjoint Hdisj]
    by_cases ms1 = ∅
    case pos Hpos =>
      rw [Hpos] at Hmsg
      simp only [Finset.map_empty, Finset.notMem_empty] at Hmsg
    case neg Hneg =>
      simp only [Finset.mem_map] at Hmsg
      obtain ⟨msg',  ⟨Hmsg₁',Hmsg₂'⟩⟩ := Hmsg
      simp only [unliftMessage] at Hmsg₂'
      simp only [unliftMessage]
      rw[←Hmsg₂']
      simp only [Finset.mem_union, Finset.mem_map']
      exact Or.inr Hmsg₁'

theorem unliftMessages_in [DecidableEq α] (msg0s : Finset (Message0 α)):
  ∀ msg0 ∈ msg0s, unliftMessage msg0 ∈ unliftMessages msg0s :=
by
  intros msg0 Hmsg0
  simp only [unliftMessages, unliftMessage, Finset.mem_map']
  assumption

theorem liftMessage_roundTrip [DecidableEq α] (ms : Finset (Message0 α)):
  liftMessages (unliftMessages ms) = ms :=
by
  simp only [liftMessages, unliftMessages]
  refine Finset.ext_iff.mpr ?_
  intro msg
  constructor
  case mp =>
    simp only [liftMessage, unliftMessage, Finset.mem_map, Function.Embedding.coeFn_mk,
      exists_exists_and_eq_and, forall_exists_index, and_imp]
    intro x hmsg heq
    rw[←heq]
    exact hmsg
  case mpr =>
    intro Hmsg
    simp only [liftMessage, unliftMessage, Finset.mem_map, Function.Embedding.coeFn_mk,
      exists_exists_and_eq_and]
    exists msg


theorem unliftMessage_roundTrip [DecidableEq α] (ms : Finset (Message α)) (msg : Message α):
  msg ∈ ms
  → msg ∈ unliftMessages (liftMessages ms) :=
by
  intros Hmsg
  simp only [unliftMessages, liftMessages, Finset.mem_map, exists_exists_and_eq_and]
  exists msg
  simp only [Hmsg, true_and]
  simp only [unliftMessage, liftMessage, Function.Embedding.coeFn_mk]
  exact injectPrio_abs msg

theorem unlift_roundTrip_in [DecidableEq α] (ms : Finset (Message α)) (msg0 : Message0 α):
    unliftMessage msg0 ∈ ms → msg0 ∈ liftMessages ms :=
by
  intro Hmsg0
  simp only [unliftMessage] at Hmsg0
  simp only [liftMessages, liftMessage, Finset.mem_map, Function.Embedding.coeFn_mk]
  exists (unliftMessage msg0)

def newMessages [DecidableEq α] (mq0 mq0' : MQ0 α ctx) :=
  mq0'.messages \ mq0.messages

theorem newMessages_Sub [DecidableEq α] (mq0 mq0' : MQ0 α ctx):
  (newMessages mq0 mq0') ⊆ mq0'.messages :=
by
  simp only [newMessages, sdiff_le_iff, Finset.sup_eq_union', Finset.subset_union_right]

theorem newMessages_Disjoint [DecidableEq α] (mq0 mq0' : MQ0 α ctx):
  Disjoint (newMessages mq0 mq0') mq0.messages :=
by
  simp only [newMessages]
  exact Finset.sdiff_disjoint

def delMessages [DecidableEq α] (mq0 mq0' : MQ0 α ctx) :=
  mq0.messages \ mq0'.messages

theorem delMessages_Sub [DecidableEq α] (mq0 mq0' : MQ0 α ctx):
  (delMessages mq0 mq0') ⊆ mq0.messages :=
by
  simp only [delMessages, sdiff_le_iff, Finset.sup_eq_union', Finset.subset_union_right]

theorem delMessages_Disjoint [DecidableEq α] (mq0 mq0' : MQ0 α ctx):
  Disjoint (delMessages mq0 mq0') mq0'.messages :=
by
  simp only [delMessages]
  exact Finset.sdiff_disjoint

theorem newDelMessages_Disjoint [DecidableEq α] (mq0 mq0' : MQ0 α ctx):
  Disjoint (newMessages mq0 mq0')
           (delMessages mq0 mq0') :=
by
  simp only [newMessages, delMessages]
  exact disjoint_sdiff_sdiff

theorem newDelMessages_Disjoint' [DecidableEq α] (mq0 mq0' : MQ0 α ctx):
  Disjoint (unliftMessages (newMessages mq0 mq0'))
           (unliftMessages (delMessages mq0 mq0')) :=
by
  rw [@Finset.disjoint_iff_ne]
  intros msg₁ Hmsg₁ msg₂ Hmsg₂
  have Hmsg₁': liftMessage msg₁ ∈ liftMessages (unliftMessages (newMessages mq0 mq0')) := by
    exact liftMessages_in (unliftMessages (newMessages mq0 mq0')) msg₁ Hmsg₁
  have Hmsg₂': liftMessage msg₂ ∈ liftMessages (unliftMessages (delMessages mq0 mq0')) := by
    exact liftMessages_in (unliftMessages (delMessages mq0 mq0')) msg₂ Hmsg₂
  simp only [liftMessage_roundTrip] at Hmsg₁' Hmsg₂'
  simp only [newMessages, Finset.mem_sdiff] at Hmsg₁'
  simp only [delMessages, Finset.mem_sdiff] at Hmsg₂'
  intro Hcontra
  simp only [Hcontra] at Hmsg₁' Hmsg₂'
  obtain ⟨Hmsg₁', Hmsg₁''⟩ := Hmsg₁'
  obtain ⟨Hmsg₂', Hmsg₂''⟩ := Hmsg₂'
  contradiction

def updateMessages [DecidableEq α] (mq1 : MQ1 α ctx) (mq0' : MQ0 α ctx.toBoundedCtx) :=
  (mq1.messages \ (unliftMessages (delMessages mq1.lift mq0')))
  ∪ (unliftMessages (newMessages mq1.lift mq0'))

theorem updateMessages_prop₁ [DecidableEq α] (mq1 : MQ1 α ctx) (mq0' : MQ0 α ctx.toBoundedCtx):
  ∀ msg0 ∈ mq0'.messages,
    msg0 ∉ mq1.lift.messages
    → (unliftMessage msg0) ∈ updateMessages mq1 mq0' :=
by
  intros msg0 Hmsg0₁ Hmsg0₂
  have Hnew: msg0 ∈ (newMessages mq1.lift mq0') := by
    simp only [newMessages, MQ1.lift, Finset.mem_sdiff, Hmsg0₁, true_and]
    simp only [MQ1.lift] at Hmsg0₂
    exact Hmsg0₂
  unfold updateMessages
  rw [@Finset.mem_union]
  right
  exact unliftMessages_in (newMessages mq1.lift mq0') msg0 Hnew

theorem updateMessages_prop₂ [DecidableEq α] (mq1 : MQ1 α ctx) (mq0' : MQ0 α ctx.toBoundedCtx):
  ∀ msg0 ∈ mq0'.messages,
    msg0 ∈ mq1.lift.messages
    → (unliftMessage msg0) ∈ updateMessages mq1 mq0' :=
by
  intros msg0 Hmsg0₁ Hmsg0₂
  unfold updateMessages
  have H: unliftMessage msg0 ∈  mq1.messages \ unliftMessages (delMessages mq1.lift mq0') := by
    have Hdel : msg0 ∉ delMessages mq1.lift mq0' := by
      unfold delMessages
      simp only [MQ1.lift, Finset.mem_sdiff, Hmsg0₁, not_true_eq_false, and_false,
        not_false_eq_true]
    have Hmsg0₂' : unliftMessage msg0 ∈ mq1.messages := by
      exact (Finset.mem_map' liftMessage).mp Hmsg0₂
    have Hdel' : unliftMessage msg0 ∉ unliftMessages (delMessages mq1.lift mq0') := by
      intro Hcontra
      have Hcontra': msg0 ∈ delMessages mq1.lift mq0' := by
        exact (Finset.mem_map' unliftMessage).mp Hcontra
      contradiction
    refine Finset.mem_sdiff.mpr ?_
    constructor
    · exact Hmsg0₂'
    · exact Hdel'
  exact Finset.mem_union_left (unliftMessages (newMessages mq1.lift mq0')) H

theorem updateMessages_prop [DecidableEq α] (mq1 : MQ1 α ctx) (mq0' : MQ0 α ctx.toBoundedCtx):
  ∀ msg0 ∈ mq0'.messages,
    (unliftMessage msg0) ∈ updateMessages mq1 mq0' :=
by
  intro msg0 Hmsg0
  by_cases msg0 ∈ mq1.lift.messages
  case pos Hpos =>
    exact updateMessages_prop₂ mq1 mq0' msg0 Hmsg0 Hpos
  case neg Hneg =>
    exact updateMessages_prop₁ mq1 mq0' msg0 Hmsg0 Hneg

theorem updateMessages_prop' [DecidableEq α] (mq1 : MQ1 α ctx) (mq0' : MQ0 α ctx.toBoundedCtx):
  ∀ msg0 ∈ mq0'.messages,
    msg0 ∈ liftMessages (updateMessages mq1 mq0') :=
by
  intro msg0 Hmsg0
  refine unlift_roundTrip_in (updateMessages mq1 mq0') msg0 ?_
  exact updateMessages_prop mq1 mq0' msg0 Hmsg0

theorem lift_updateᵣ [DecidableEq α] (mq1 : MQ1 α ctx) (mq0' : MQ0 α ctx.toBoundedCtx):
  mq0'.messages ⊆ liftMessages (updateMessages mq1 mq0') :=
by
  refine Finset.subset_iff.mpr ?_
  intros msg Hmsg
  exact updateMessages_prop' mq1 mq0' msg Hmsg

theorem lift_updateₗ [DecidableEq α] (mq1 : MQ1 α ctx) (mq0' : MQ0 α ctx.toBoundedCtx):
 liftMessages (updateMessages mq1 mq0') ⊆ mq0'.messages :=
by
  refine Finset.subset_iff.mpr ?_
  intro msg0
  simp only [liftMessages, liftMessage, updateMessages, unliftMessages, unliftMessage, delMessages,
    MQ1.lift, newMessages, Finset.mem_map, Finset.mem_union, Finset.mem_sdiff,
    Function.Embedding.coeFn_mk, ↓existsAndEq, and_true, not_exists, not_and, and_imp,
    forall_exists_index]
  intros msg Hmsg Hlift
  cases Hmsg
  case inl Hmsg =>
    obtain ⟨H₁,H₂⟩ := Hmsg
    have H₂' := H₂ msg H₁
    by_cases msg0 ∈ mq0'.messages
    case pos Hpos =>
      exact Hpos
    case neg Hneg =>
      rw [Hlift] at H₂'
      have H₂'' := H₂' Hneg
      rw [←Hlift] at H₂''
      have Hcontra: injectPrio msg.toMessage0 = msg := by
        exact injectPrio_abs msg
      contradiction
  case inr Hmsg =>
    obtain ⟨msg0', Hmsg0'⟩ := Hmsg
    obtain ⟨⟨H₁,H₂⟩,H₃⟩ := Hmsg0'
    rw [@Message.timestamp_ax] at H₃
    -- simp at H₃
    simp only [Hlift] at H₃
    have Hex : msg0' = msg0 := by
      -- we use the payload abstraction axiom
      exact (Message0.timestamp_ax msg0' msg0).mpr H₃
    simp only [← Hex, H₁]

theorem lift_update [DecidableEq α] (mq1 : MQ1 α ctx) (mq0' : MQ0 α ctx.toBoundedCtx):
 liftMessages (updateMessages mq1 mq0') = mq0'.messages :=
by
  refine Finset.Subset.antisymm_iff.mpr ?_
  constructor
  · exact lift_updateₗ mq1 mq0'
  · exact lift_updateᵣ mq1 mq0'

def MQ1.unlift [DecidableEq α] (mq1 : MQ1 α ctx) (mq0' : MQ0 α ctx.toBoundedCtx) : MQ1 α ctx :=
 { clock := mq0'.clock
   messages := updateMessages mq1 mq0' }

instance [instDec: DecidableEq α] : SRefinement (MQ0 α ctx.toBoundedCtx) (MQ1 α ctx) where
  unlift := MQ1.unlift
  lift_unlift := by
    intros mq1 mq0'
    simp only [FRefinement.lift, MQ1.lift]
    intros Hinv Hainv'
    apply MQ0.ext
    case clock =>
      simp only [MQ1.unlift]
    case messages =>
      simp only [MQ1.unlift]
      exact lift_update mq1 mq0'

  lu_default := by
    simp only [FRefinement.lift, MQ1.lift, MQ1.unlift, default]
    intros am' Ham'
    simp only [updateMessages, MQ1.lift, Finset.empty_sdiff, newMessages, Finset.empty_union]
    rw [@liftMessage_roundTrip]
    simp only [liftMessages, Finset.map_empty, Finset.sdiff_empty]

def MQ1.Init [instDec: DecidableEq α] : InitREvent (MQ0 α ctx.toBoundedCtx) (MQ1 α ctx) Unit Unit :=
  newInitREvent'' MQ0.Init.toInitEvent {
    init _ := { messages := ∅, clock := 0}
    safety _ := by simp only [Machine.invariant, Finset.card_empty, Nat.zero_le,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_self]
    strengthening _ := by simp only [InitREvent.toInitEvent, MQ0.Init, newInitREvent'',
      newInitREvent, InitREventSpec''.toInitREventSpec, InitEventSpec''.toInitEventSpec,
      InitEventSpec.to_InitEvent]
    simulation _ := by simp only [Refinement.refine, MQ0.Init, newInitREvent'', newInitREvent,
      InitREventSpec''.toInitREventSpec, InitEventSpec''.toInitEventSpec,
      InitEventSpec.to_InitEvent, InitREvent.toInitEvent, FRefinement.lift, lift, liftMessages,
      Finset.map_empty]
  }

def MQ1.Enqueue [DecidableEq α] : OrdinaryREvent (MQ0 α ctx.toBoundedCtx) (MQ1 α ctx) (α × Prio) Unit α Unit :=
  newFREvent' MQ0.Enqueue.toOrdinaryEvent {
    lift_in := fun (x, _) => x
    guard := fun mq (x, px) => mq.messages.card < ctx.maxCount
                               ∧ ctx.minPrio ≤ px ∧ px ≤ ctx.maxPrio
    action := fun mq (x, px) _  =>
                { messages := mq.messages ∪ {⟨⟨x, mq.clock⟩, px⟩},
                  clock := mq.clock + 1 }

    safety := fun mq (x, px) => by
      intro Hinv
      have Hclk := MQ1.clock_free mq Hinv
      revert Hinv
      simp only [Machine.invariant, Finset.union_singleton, Finset.mem_insert, forall_eq_or_imp,
        true_and, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hgrd₁ Hgrd₂ Hgrd₃
      constructor
      · have Hcard : (mq.messages ∪ {⟨⟨x, mq.clock⟩, px⟩}).card = mq.messages.card + 1 := by
          apply Finset_notElem_card
          intro Hcontra
          exact Hclk x px Hcontra
        simp only [←Finset.singleton_union,Finset.union_comm]
        rw [Hcard]
        exact Hgrd₁
      constructor
      · apply And.intro  (Clock.succ_lt mq.clock)
        intro msg Hmsg
        exact Nat.lt_succ_of_lt (Hinv₂ msg Hmsg)
      repeat constructor
      · intro msg Hmsg
        exact Iff.symm
          (Message.timestamp_ax  { payload := x, timestamp := mq.clock, prio := px } msg)
      · intro msg Hmsg
        constructor
        · exact Iff.symm
            (Message.timestamp_ax  msg { payload := x, timestamp := mq.clock, prio := px })
        · intro msg₂ Hmsg₂
          exact Iff.symm (Message.timestamp_ax msg msg₂)
      · constructor
        · apply And.intro Hgrd₂ Hgrd₃
        · intro msg Hmsg
          exact Hinv₄ msg Hmsg




    strengthening := fun mq (x, px) => by
      simp only [Machine.invariant, OrdinaryREvent.toOrdinaryEvent, MQ0.Enqueue, newFREvent',
        newFREvent, newREvent, FREventSpec'.toFREventSpec, EventSpec'.toEventSpec,
        FREventSpec.toREventSpec, EventSpec.to_Event, Finset.union_singleton, FRefinement.lift,
        lift, liftMessages, Finset.card_map, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hgrd₁ Hgrd₂ Hgrd₃
      exact Hgrd₁

    simulation := fun mq (x, px) => by
      simp only [Machine.invariant, FRefinement.lift, lift, MQ0.Enqueue, newFREvent', newFREvent,
        newREvent, FREventSpec'.toFREventSpec, EventSpec'.toEventSpec, FREventSpec.toREventSpec,
        EventSpec.to_Event, OrdinaryREvent.toOrdinaryEvent, Finset.union_singleton, MQ0.mk.injEq,
        true_and, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hgrd₁ Hgrd₂ Hgrd₃
      simp only [liftMessages, liftMessage, Finset.map_insert, Function.Embedding.coeFn_mk]

  }

def MQ1.priorities [DecidableEq α] (mq : MQ1 α ctx) : Finset Prio :=
  Finset.fold (·∪·) ∅ (fun msg => {msg.prio}) mq.messages

theorem MQ1_prios_in [DecidableEq α] (mq : MQ1 α ctx):
  ∀ msg ∈ mq.messages, msg.prio ∈ mq.priorities :=
by
  simp only [MQ1.priorities]
  induction mq.messages using Finset.induction_on
  case empty => simp only [Finset.notMem_empty, Finset.fold_empty, imp_self, implies_true]
  case insert msg messages Hmsg Hind =>
    simp only [Finset.mem_insert, Finset.fold_insert_idem, Finset.singleton_union, forall_eq_or_imp,
      true_or, true_and]
    intros msg' Hmsg'
    right
    exact Hind msg' Hmsg'

def MQ1.maxPrio [DecidableEq α] (mq : MQ1 α ctx) : Prio :=
  Finset.fold max 0 id mq.priorities

theorem MQ1.maxPrio_zero [DecidableEq α] (mq : MQ1 α ctx):
  mq.priorities = ∅ → mq.maxPrio = 0 :=
by
  intro Hp
  simp only [maxPrio, id_eq]
  simp only [Hp, Finset.fold_empty]

theorem MQ1.maxPrio_max [DecidableEq α] (mq : MQ1 α ctx) :
  ∀ msg ∈ mq.messages, msg.prio ≤ mq.maxPrio :=
by
  simp only [maxPrio, id_eq]
  intro msg Hmsg
  rw [@Finset.le_fold_max]
  right
  exists msg.prio
  constructor
  · exact MQ1_prios_in mq msg Hmsg
  · exact Preorder.le_refl msg.prio

theorem MQ1.maxPrio_in [DecidableEq α] (mq : MQ1 α ctx):
  Finset.Nonempty mq.priorities
  → mq.maxPrio ∈ mq.priorities :=
by
  simp only [maxPrio, id_eq]
  induction mq.priorities using Finset.induction
  case empty => simp only [Finset.not_nonempty_empty, Finset.fold_empty, Finset.notMem_empty,
    imp_self]
  case insert p ps Hp Hind =>
    rw [@Finset.mem_insert]
    intro Hne
    by_cases ps.Nonempty
    case pos Hne' =>
      have Hind' := Hind Hne'
      by_cases p ≤ Finset.fold max 0 (fun x => x) ps
      case pos Hp =>
        simp only [Finset.fold_insert_idem, Hp, sup_of_le_right]
        right
        exact Hind Hne'
      case neg Hp =>
        simp only [Finset.fold_insert_idem, sup_eq_left]
        left
        exact le_of_not_ge Hp

    case neg He =>
      simp only [Finset.fold_insert_idem, sup_eq_left]
      simp only [Finset.not_nonempty_iff_eq_empty] at *
      simp only [He, Finset.fold_empty,Finset.notMem_empty,or_false]
      exact left_eq_inf.mp rfl


theorem MQ1.msgEx [DecidableEq α] (mq : MQ1 α ctx):
  ∀ prio ∈ mq.priorities, ∃ msg ∈ mq.messages, msg.prio = prio :=
by
  unfold MQ1.priorities
  induction mq.messages using Finset.induction
  case empty => simp only [Finset.fold_empty, Finset.notMem_empty, false_and, exists_false,
    imp_self, implies_true]
  case insert msg messages Hmsg Hind =>
    simp only [Finset.fold_insert_idem, Finset.singleton_union, Finset.mem_insert, exists_eq_or_imp,
      forall_eq_or_imp, true_or, true_and]
    intro msg' Hmsg'
    exact Or.symm (Or.intro_left (msg.prio = msg') (Hind msg' Hmsg'))

theorem MQ1.Nonempty  [DecidableEq α] (mq : MQ1 α ctx):
  Finset.Nonempty mq.messages
  → Finset.Nonempty mq.priorities :=
by
  intro Hne
  by_cases mq.priorities = ∅
  case pos Hpos =>
    have Hex : ∃ msg, msg ∈ mq.messages := by
      exact Hne
    obtain ⟨msg, Hmsg⟩ := Hex
    have Hprio : msg.prio ∈ mq.priorities := by
      exact MQ1_prios_in mq msg Hmsg
    simp only [Hpos, Finset.notMem_empty] at Hprio
  case neg Hneg =>
    exact Finset.nonempty_iff_ne_empty.mpr Hneg

theorem MQ1.maxElemEx [DecidableEq α] (mq : MQ1 α ctx):
  Finset.Nonempty mq.messages
  → ∃ msg ∈ mq.messages, msg.prio = mq.maxPrio :=
by
  intro Hne
  refine msgEx mq mq.maxPrio ?_
  refine maxPrio_in mq ?_
  exact Nonempty mq Hne

theorem Finset_map_sdiff [DecidableEq α] [DecidableEq β] (s t : Finset α) (f : α ↪ β):
  Finset.map f (s \ t) = (Finset.map f s) \ (Finset.map f t) :=
by
  induction s using Finset.induction
  case empty => simp only [Finset.empty_sdiff, Finset.map_empty]
  case insert x xs Hx Hind =>
    simp only [Finset.map_insert]
    by_cases f x ∈ Finset.map f xs
    case pos Hfx =>
      have Hx' : x ∈ xs := by exact (Finset.mem_map' f).mp Hfx
      contradiction
    case neg Hfx =>
      by_cases x ∈ t
      case pos Hxx =>
        rw [Finset.insert_sdiff_of_mem xs Hxx]
        simp only [Hind]
        have Hfx' : f x ∈ Finset.map f t := by
          exact (Finset.mem_map' f).mpr Hxx
        exact Eq.symm (Finset.insert_sdiff_of_mem (Finset.map f xs) Hfx')
      case neg Hxx =>
        rw [Finset.insert_sdiff_of_notMem xs Hxx]
        rw [@Finset.map_insert]
        simp only [Hind]
        have Hfx' : f x ∉ Finset.map f t := by
          rwa [@Finset.mem_map']
        exact Eq.symm (Finset.insert_sdiff_of_notMem (Finset.map f xs) Hfx')

def MQ1.Dequeue [DecidableEq α] : OrdinaryRNDEvent (MQ0 α ctx.toBoundedCtx) (MQ1 α ctx) Unit (α × Prio) Unit α :=
  newRNDEvent MQ0.Dequeue.toOrdinaryNDEvent {
    lift_in := id
    lift_out := fun (x, _) => x
    guard mq _ := mq.messages ≠ ∅
    effect := fun mq _ _ ((y, py), mq') =>
                ∃ msg ∈ mq.messages, y = msg.payload ∧ py = msg.prio
                                     ∧ mq' = {mq with messages := mq.messages \ {msg}}
                                     ∧ ∀ msg' ∈ mq.messages, msg' ≠ msg → msg'.prio ≤ msg.prio

    safety mq _ := by
      simp only [Machine.invariant, ne_eq, forall_exists_index, and_imp, Prod.forall]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hgrd y py mq' msg Hmsg Hy Hpy Hmq' Hprio
      have Hsub: mq'.messages ⊆ mq.messages := by
        simp only [Hmq', sdiff_le_iff, Finset.sup_eq_union', Finset.singleton_union,
          Finset.subset_insert]
      constructor
      · simp only [Hmq']
        have Hcard : (mq.messages \ {msg}).card ≤ mq.messages.card := by
          exact Finset_card_sdiff_le mq.messages {msg}
        exact Nat.le_trans Hcard Hinv₁
      constructor
      · intro msg' Hmsg'
        simp only [Hmq']
        have Hmsg'' : msg' ∈ mq.messages := by
          exact Hsub Hmsg'
        exact Hinv₂ msg' (Hsub Hmsg')
      constructor
      · intros msg₁ Hmsg₁ msg₂ Hmsg₂
        exact Hinv₃ msg₁ (Hsub Hmsg₁) msg₂ (Hsub Hmsg₂)
      · intros msg Hmsg
        exact Hinv₄ msg (Hsub Hmsg)

    feasibility mq x := by
      simp only [Machine.invariant, ne_eq, ↓existsAndEq, true_and, Prod.exists, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hgrd
      have Hne : mq.messages.Nonempty := by exact Finset.nonempty_iff_ne_empty.mpr Hgrd
      obtain ⟨msg, ⟨Hmsg, Hprio⟩⟩ := MQ1.maxElemEx mq Hne
      exists msg
      apply And.intro Hmsg
      intro msg' Hmsg' Hneq
      rw[Hprio]
      exact maxPrio_max mq msg' Hmsg'


    strengthening mq _ := by
      simp only [Machine.invariant, ne_eq, Refinement.refine, FRefinement.lift, lift, liftMessages,
        OrdinaryRNDEvent.toOrdinaryNDEvent, MQ0.Dequeue, newRNDEvent,
        ConvergentEvent.toOrdinaryEvent, OrdinaryEvent.toOrdinaryNDEvent, _Event.to_NDEvent,
        NDEventSpec.to_NDEvent, and_true, id_eq, forall_eq, Finset.map_eq_empty, imp_self,
        implies_true]

    simulation mq _ := by
      simp only [Machine.invariant, ne_eq, Refinement.refine, FRefinement.lift, lift,
        OrdinaryRNDEvent.toOrdinaryNDEvent, MQ0.Dequeue, newRNDEvent,
        ConvergentEvent.toOrdinaryEvent, OrdinaryEvent.toOrdinaryNDEvent, _Event.to_NDEvent,
        NDEventSpec.to_NDEvent, and_true, id_eq, exists_eq_right, MQ0.mk.injEq, forall_eq,
        forall_exists_index, and_imp, Prod.forall]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hgrd y py mq' msg Hmsg Hy Hpy Hmq' Hprio
      simp only [liftMessages, liftMessage, Finset.mem_map, Function.Embedding.coeFn_mk, Hmq',
        true_and, exists_exists_and_eq_and]
      exists msg
      simp only [Hmsg, Hy, true_and]
      simp only [Finset_map_sdiff, Finset.map_singleton, Function.Embedding.coeFn_mk]

  }

def MQ1.minPrio [DecidableEq α] (mq : MQ1 α ctx) : Prio :=
  Finset.fold min mq.maxPrio id mq.priorities

theorem MQ1.minPrio_zero [DecidableEq α] (mq : MQ1 α ctx):
  mq.priorities = ∅ → mq.minPrio = 0 :=
by
  intro Hps
  have Hmax : mq.maxPrio = 0 := by
    apply maxPrio_zero ; assumption
  simp only [minPrio, id_eq]
  simp only [Hmax, Hps, Finset.fold_empty]

theorem minPrio_le_max_aux (ps : Finset Prio) (df : Prio):
  ps.fold min df id ≤ df :=
by
  induction ps using Finset.induction
  case empty => simp only [id_eq, Finset.fold_empty, Std.le_refl]
  case insert p ps Hp Hind =>
    simp only [id_eq, Finset.fold_insert_idem, min_le_iff]
    by_cases p ≤ df
    case pos Hpos =>
      simp only [Hpos, true_or]
    case neg Hneg =>
      right
      exact Hind

theorem MQ1.minPrio_le_max [DecidableEq α] (mq : MQ1 α ctx):
  mq.minPrio ≤ mq.maxPrio :=
by
  apply minPrio_le_max_aux

theorem minPrio_le_aux (ps : Finset Prio) (df : Prio):
  ∀ p ∈ ps, ps.fold min df id ≤ p :=
by
  induction ps using Finset.induction
  case empty => simp only [Finset.notMem_empty, id_eq, Finset.fold_empty, IsEmpty.forall_iff,
    implies_true]
  case insert q ps Hq Hind =>
    simp only [Finset.mem_insert, id_eq, Finset.fold_insert_idem, min_le_iff, forall_eq_or_imp,
      Std.le_refl, true_or, true_and]
    intros p Hp
    by_cases q ≤ p
    case pos Hpos =>
      simp only [Hpos, true_or]
    case neg Hneg =>
      right
      exact Hind p Hp

theorem MQ1.minPrio_le [DecidableEq α] (mq : MQ1 α ctx):
  ∀ p ∈ mq.priorities, mq.minPrio ≤ p :=
by
  apply minPrio_le_aux

theorem minPrio_in_aux (ps : Finset Prio) (df : Prio):
  ps.fold min df id ∈ ps ∪ {df} :=
by
  induction ps using Finset.induction
  case empty => simp only [Finset.empty_union, id_eq, Finset.fold_empty, Finset.mem_singleton]
  case insert q ps Hq Hind =>
    simp only [Finset.insert_union]
    simp only [id_eq, Finset.fold_insert_idem, Finset.mem_insert, inf_eq_left]

    simp only [Finset.union_singleton, id_eq, Finset.mem_insert] at Hind
    cases Hind
    case inl Hind =>
      by_cases q ≤ Finset.fold min df (fun x => x) ps
      case pos Hpos =>
        left
        exact Hpos
      case neg Hneg =>
        right
        have Hmin : q ⊓ Finset.fold min df (fun x => x) ps = Finset.fold min df (fun x => x) ps := by
          simp only [inf_eq_right]
          exact le_of_not_ge Hneg
        simp only [Finset.union_singleton, Hmin, Finset.mem_insert]
        left
        exact Hind
    case inr Hind =>
      grind only [= min_def, = Finset.mem_union]


theorem MQ1.minPrio_in [DecidableEq α] (mq : MQ1 α ctx):
  mq.minPrio ∈ mq.priorities ∪ {mq.maxPrio} :=
by
  apply minPrio_in_aux

theorem minPrio_in_aux' (ps : Finset Prio) (df : Prio):
  ps ≠ ∅ → ∀ p ∈ ps, p ≤ df → ps.fold min df id ∈ ps :=
by
  have Haux := minPrio_in_aux ps df
  intros Hne p Hp₁ Hp₂
  simp only [Finset.union_singleton, id_eq, Finset.mem_insert] at Haux
  cases Haux
  case inl Haux =>
    simp only [id_eq, Haux]
    have Hdf := minPrio_le_aux ps df p Hp₁
    simp only [id_eq, Haux] at Hdf
    have Heq: p = df := by
      apply le_antisymm <;> assumption
    simp only [← Heq, Hp₁]
  case inr Haux =>
    simp only [id_eq, Haux]

theorem MQ1.minPrio_in' [DecidableEq α] (mq : MQ1 α ctx):
  mq.priorities ≠ ∅
  → mq.minPrio ∈ mq.priorities :=
by
  intro Hne
  have Hcut : mq.minPrio ∈ mq.priorities ∪ {mq.maxPrio} := by exact minPrio_in mq
  simp only [Finset.union_singleton, Finset.mem_insert] at Hcut
  cases Hcut
  case inr Hin => exact Hin
  case inl Heq =>
    rw [Heq]
    refine maxPrio_in mq ?_
    exact Finset.nonempty_iff_ne_empty.mpr Hne

theorem MQ1.minPrio_empty [DecidableEq α] (mq : MQ1 α ctx):
  mq.priorities = ∅
  → mq.minPrio = mq.maxPrio :=
by
  intro Hne
  have Hcut : mq.minPrio ∈ mq.priorities ∪ {mq.maxPrio} := by exact minPrio_in mq
  simp only [Finset.union_singleton, Finset.mem_insert] at Hcut
  cases Hcut
  case inr Hin => simp only [Hne, Finset.notMem_empty] at Hin
  case inl Heq => exact Heq

theorem MQ1.minPrio_min [DecidableEq α] (mq : MQ1 α ctx) :
  ∀ msg ∈ mq.messages, mq.minPrio ≤ msg.prio :=
by
  intros msg Hmsg
  have Hin: msg.prio ∈ mq.priorities := by exact MQ1_prios_in mq msg Hmsg
  exact minPrio_le mq msg.prio Hin

def MQ1.Discard [DecidableEq α] : OrdinaryRNDEvent (MQ0 α ctx.toBoundedCtx) (MQ1 α ctx) Unit (Finset (Message α)) Unit (Finset (Message0 α)) :=
  newRNDEvent MQ0.Discard.toOrdinaryNDEvent {
    lift_in := id
    lift_out ms := Finset.map liftMessage ms
    guard mq _ := mq.messages ≠ ∅
    effect := fun mq _ _ (y, mq') =>
                mq'.clock = mq.clock
                ∧  (∃ ms : Finset (Message α),
                     ms ⊆ mq.messages ∧ ms ≠ ∅ ∧ mq'.messages = mq.messages \ ms
                     ∧ (∀ msg₁ ∈ ms, ∀ msg₂ ∈ mq'.messages, msg₁.prio ≤ msg₂.prio )
                     ∧ y = ms)

    safety := fun mq _ => by
      simp only [Machine.invariant, ne_eq, ↓existsAndEq, and_true, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hgrd ms mq' Hclk Hms₁ Hms₂ Hmq' Hprio
      simp only [Hmq', Finset.mem_sdiff, and_imp] at Hprio
      simp only [Hmq', Finset.mem_sdiff, and_imp]
      constructor
      · rw [Finset.card_sdiff]
        simp only [Nat.sub_le_iff_le_add]
        exact Nat.le_add_right_of_le Hinv₁
      constructor
      · simp only [Hclk]
        intros msg Hmsg₁ Hmsg₂
        exact Hinv₂ msg Hmsg₁
      constructor
      · intros msg₁ Hmsg₁ msg₂ Hmsg₂ Hts Hne
        exact Hinv₃ msg₁ Hmsg₁ Hmsg₂ Hts
      · intros msg Hmsg Hmsg'
        exact Hinv₄ msg Hmsg

    feasibility := fun mq _ => by
      simp only [Machine.invariant, ne_eq, ↓existsAndEq, and_true, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hgrd
      have Hne : mq.priorities ≠ ∅ := by
        refine Finset.nonempty_iff_ne_empty.mp ?_
        refine Nonempty mq ?_
        exact Finset.nonempty_iff_ne_empty.mpr Hgrd
      have Hex : ∃ msg ∈ mq.messages, msg.prio = mq.minPrio := by
        refine msgEx mq mq.minPrio ?_
        exact minPrio_in' mq Hne
      obtain ⟨msg, Hmsg⟩ := Hex
      exists {msg}
      exists {mq with messages := mq.messages \ {msg}}
      simp only [Finset.singleton_subset_iff, Finset.singleton_ne_empty, not_false_eq_true,
        Finset.mem_singleton, Finset.mem_sdiff, and_imp, forall_eq, true_and]
      obtain ⟨Hmsg₁, Hmsg₁'⟩ := Hmsg
      simp only [Hmsg₁, true_and]
      intros msg₂ Hmsg₂ Hneq
      rw [Hmsg₁']
      exact minPrio_min mq msg₂ Hmsg₂

    strengthening := fun mq _ => by
      simp [Machine.invariant, Refinement.refine, MQ0.Discard, FRefinement.lift, liftMessages]

    simulation := fun mq _ => by
      simp only [Machine.invariant, ne_eq, ↓existsAndEq, and_true, Refinement.refine,
        FRefinement.lift, lift, liftMessages, OrdinaryRNDEvent.toOrdinaryNDEvent, MQ0.Discard,
        newRNDEvent, NDEventSpec.to_NDEvent, id_eq, Finset.map_eq_empty, exists_eq_right, forall_eq,
        Finset.map_subset_map, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hgrd ms m Hclk Hms₁ Hms₂ Hmq' Hprio
      constructor
      · exact Hclk
      · apply And.intro Hms₁
        apply And.intro Hms₂
        simp only [Hmq']
        exact Finset_map_sdiff mq.messages ms liftMessage


  }

def shiftPrio  [DecidableEq α] (n : Nat) (msg : Message α) : Message α :=
  { msg with prio := msg.prio + (Prio.mk n) }

def shiftPrio' [DecidableEq α] (n : Nat) : Message α ↪ Message α := {
  toFun := shiftPrio n
  inj' := fun m₁ m₂ Heq => by
    simp only [shiftPrio, Message.mk.injEq] at Heq
    obtain ⟨Heq₁, Heq₂⟩ := Heq
    cases m₁
    case _ x₁ p₁ =>
    cases m₂
    case _ x₂ p₂ =>
      simp only [Message.mk.injEq] at *
      cases p₁
      case mk p₁ =>
      cases p₂
      case mk p₂ =>
        simp only [Prio.mk.injEq]
        have Heq₂' : Prio.mk p₁ = Prio.mk p₂ := by
          exact Prio_Add_cancel_left { prio := p₁ } { prio := p₂ } { prio := n } Heq₂
        simp only [Prio.mk.injEq] at Heq₂'
        simp only [Heq₁, Heq₂', and_self]
}

def MQ1.ShiftPrio [DecidableEq α] : OrdinaryRDetEvent (MQ0 α ctx.toBoundedCtx) (MQ1 α ctx) Nat Unit :=
  newConcreteFREvent {
    guard mq n := (MQ1.maxPrio mq) + n ≤ ctx.maxPrio
    action mq n grd :=
      let mq' := { mq with messages := Finset.map (shiftPrio' n) mq.messages }
      ((), mq')

    safety mq n := by
      simp only [Machine.invariant, shiftPrio', Finset.card_map, Finset.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, EmbeddingLike.apply_eq_iff_eq]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hgrd
      constructor
      · exact Hinv₁
      constructor
      · intros msg Hmsg ; exact Hinv₂ msg Hmsg
      constructor
      · intros msg₁ Hmsg₁ msg₂ Hmsg₂
        constructor
        · intro Hts
          exact (Hinv₃ msg₁ Hmsg₁ msg₂ Hmsg₂).1 Hts
          -- constructor <;> simp [Heq]
        · intro Heq
          cases msg₁
          case mk m₁ p₁ =>
          cases msg₂
          case mk m₂ p₂ =>
            simp only [Message.mk.injEq] at Heq
            simp only [Heq]

      · intros msg Hmsg
        constructor
        · have H₁ : ctx.minPrio ≤ msg.prio := by
            apply (Hinv₄ msg Hmsg).1
          exact Prio_Add_le_left ctx.minPrio msg.prio { prio := n } H₁
        · have H₂ : msg.prio ≤ ctx.maxPrio := by
            apply (Hinv₄ msg Hmsg).2
          have Hp: msg.prio ≤ mq.maxPrio := by
            exact maxPrio_max mq msg Hmsg
          have H₃ : msg.prio + n ≤ mq.maxPrio + n := by
            exact Nat.add_le_add_right Hp n
          exact
            Preorder.le_trans (msg.prio + { prio := n })
              {
                prio :=
                  (match mq.maxPrio with
                    | { prio := p } => p) +
                    n }
              ctx.maxPrio H₃ Hgrd

    simulation mq n := by
      simp only [Machine.invariant, FRefinement.lift, lift, MQ0.mk.injEq, true_and, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hgrd
      simp only [liftMessages, Finset.map_inj]
      refine Finset.ext_iff.mpr ?_
      intro msg
      constructor
      case mp =>
        intro Hmsg
        simp only [shiftPrio', Finset.mem_map]
        exists { msg with prio := msg.prio + (Prio.mk n)}
        constructor
        case left =>
          have Heq : { msg with prio := msg.prio + (Prio.mk n)} = msg := by
            exact
              (Message.timestamp_ax
                    { toMessage0 := msg.toMessage0, prio := msg.prio + { prio := n } } msg).mpr
                rfl
          simp only [Heq]
          exact Hmsg
        case right =>
          exact
            (Message.timestamp_ax
                  { toMessage0 := msg.toMessage0, prio := msg.prio + { prio := n } + { prio := n } }
                  msg).mpr
              rfl

      case mpr =>
        simp only [shiftPrio', Finset.mem_map, forall_exists_index, and_imp]
        intro msg' Hmsg' Heq
        have Heq': msg'.timestamp = msg.timestamp := by
          rw [←Heq]
          cases msg'
          case mk msg prio =>
            simp only
            unfold shiftPrio
            cbv


        have Heq'': msg' = msg := by
          exact (Message.timestamp_ax msg' msg).mpr Heq'
        rw [←Heq'']
        exact Hmsg'

  }


end MQueue
