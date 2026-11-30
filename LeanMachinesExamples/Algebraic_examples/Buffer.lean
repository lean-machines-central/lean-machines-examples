
import LeanMachines.Event.Basic
import LeanMachines.Event.Ordinary
import LeanMachines.Event.Convergent
import LeanMachines.NonDet.Ordinary
import LeanMachines.Event.Algebra.Ordinary

import LeanMachinesExamples.MQueue.MQ3
import LeanMachinesExamples.MQueue.Clocked

-- # Functors and Profunctors

-- if we want to specify new events that only differs from the ones already described by the
-- type of the input and the output, we want to combine our events with functions that allow us to transform
-- intro the input type and from the output type.

namespace MQueue


def MQN := MQueue.MQ3 Nat

def ContextExample : MQContext :=
  {
    maxCount := 5
    prop_maxCount := Nat.zero_lt_succ 4
    minPrio := 0
    maxPrio := 5
    minMaxOrd := Nat.zero_lt_succ 4
  }


def MachineExample : MQN ContextExample :=
  (MQueue.MQ3.Init.init (M := MQueue.MQ3 Nat ContextExample) () (by simp only [MQ3.Init,
    newInitREvent'', newInitREvent, InitREvent.toInitEvent, InitREventSpec''.toInitREventSpec,
    InitEventSpec''.toInitEventSpec, InitEventSpec.to_InitEvent])).2

instance [DecidableEq α] [Repr α] : Repr (Message α) where
  reprPrec m _ :=
  match m with
  | Message.mk x y=>
    match x with
    | Message0.mk a b =>
    "( Prio : "++ (repr y.prio) ++ ", Message : "++ (repr a) ++ ", Clk : " ++ (repr b.val)++ " )"

instance [DecidableEq α] [Repr α]: Repr (MQ3 α ctx) where
  reprPrec m _ :=
  match m with
  | MQ3.mk (MQ2.mk mc l) => "mck : " ++ (repr mc.clock.val) ++ " " ++ (repr l)


#eval! (MQueue.MQ3.Enqueue.action MachineExample ⟨2,1⟩
  (by
    simp only [ContextExample, MQ3.Enqueue, newREvent', newREvent, OrdinaryREvent.toOrdinaryEvent,
      REventSpec'.toREventSpec, EventSpec'.toEventSpec, EventSpec.to_Event, Prod.mk.eta,
      MachineExample, MQ3.Init, newInitREvent'', newInitREvent, InitREvent.toInitEvent,
      InitREventSpec''.toInitREventSpec, InitEventSpec''.toInitEventSpec,
      InitEventSpec.to_InitEvent]
    apply And.intro
    · exact Nat.lt_of_sub_eq_succ rfl
    · simp
      apply And.intro (right_eq_inf.mp rfl) (right_eq_inf.mp rfl)
  )).2

def Machine2 := (MQueue.MQ3.Enqueue.action MachineExample ⟨2,1⟩
  (by
    simp only [ContextExample, MQ3.Enqueue, newREvent', newREvent, OrdinaryREvent.toOrdinaryEvent,
      REventSpec'.toREventSpec, EventSpec'.toEventSpec, EventSpec.to_Event, Prod.mk.eta,
      MachineExample, MQ3.Init, newInitREvent'', newInitREvent, InitREvent.toInitEvent,
      InitREventSpec''.toInitREventSpec, InitEventSpec''.toInitEventSpec,
      InitEventSpec.to_InitEvent]
    apply And.intro
    · exact Nat.lt_of_sub_eq_succ rfl
    · simp
      apply And.intro (right_eq_inf.mp rfl) (right_eq_inf.mp rfl)
  )).2

def DequeueEven : OrdinaryEvent (MQ3 Nat ctx) Unit Bool :=
  (λ x => x.1 %2 == 0) <$> MQ3.Dequeue.toOrdinaryEvent

def Machine3 : MQN ContextExample := {Machine2 with queue := []}

#check MQ3.mk
#check Clocked.MClocked.mk
#check Clocked.Clock.mk
-- example : ∃ m', DequeueEven.effect Machine2 ()
--   (by
--     simp? [DequeueEven,MQ3.Dequeue,Machine2,MQ3.Enqueue,Functor.map]
--   )
--   (true,m'):=
--   by
--     simp? [DequeueEven,MQ3.Dequeue,Machine2,MQ3.Enqueue,Functor.map]
--     -- m' corresponds to the machine that is obtained after removing the message
--     -- of Machine2
--     let m' : MQN ContextExample := {Machine2 with queue := []}
--     exists m'
--     exists 2
--     constructor
--     · exists 1
--     · omega
#eval DequeueEven.action Machine2 ()
  (by
    simp only [DequeueEven, Functor.map, mapEvent, map_Event, MQ3.Dequeue, newRDetEvent,
      OrdinaryRNDEvent.toOrdinaryNDEvent, ne_eq, EventSpec.to_Event,
      OrdinaryRDetEvent.toOrdinaryEvent, Machine2, MQ3.Enqueue, newREvent', newREvent,
      OrdinaryREvent.toOrdinaryEvent, MQ3.enqueue_action, REventSpec'.toREventSpec,
      EventSpec'.toEventSpec, ge_iff_le, Prod.mk.eta, MachineExample, MQ3.Init, newInitREvent'',
      newInitREvent, InitREvent.toInitEvent, InitREventSpec''.toInitREventSpec,
      InitEventSpec''.toInitEventSpec, InitEventSpec.to_InitEvent, List.orderedInsert_nil,
      List.cons_ne_self, not_false_eq_true]
  )


def Machine4 := (MQueue.MQ3.Enqueue.action Machine3 ⟨3,1⟩
  (by
    simp only [ContextExample, MQ3.Enqueue, newREvent', newREvent, OrdinaryREvent.toOrdinaryEvent,
      REventSpec'.toREventSpec, EventSpec'.toEventSpec, EventSpec.to_Event, Prod.mk.eta]
    apply And.intro
    · exact Nat.lt_of_sub_eq_succ rfl
    · simp
      apply And.intro (right_eq_inf.mp rfl) (right_eq_inf.mp rfl)
  )).2


#eval DequeueEven.action Machine4 ()
  (by
    simp only [DequeueEven, Functor.map, mapEvent, map_Event, MQ3.Dequeue, newRDetEvent,
      OrdinaryRNDEvent.toOrdinaryNDEvent, ne_eq, EventSpec.to_Event,
      OrdinaryRDetEvent.toOrdinaryEvent, Machine4, MQ3.Enqueue, newREvent', newREvent,
      OrdinaryREvent.toOrdinaryEvent, MQ3.enqueue_action, REventSpec'.toREventSpec,
      EventSpec'.toEventSpec, ge_iff_le, Prod.mk.eta, Machine3, List.orderedInsert_nil,
      List.cons_ne_self, not_false_eq_true]
  )


def EnqueueChoice [DecidableEq α] (choose : List α → α): OrdinaryEvent (MQ3 α ctx) (List α × Prioritized.Prio) Unit :=
  Profunctor.dimap (λ (l,p) => (choose l,p)) id MQ3.Enqueue.toOrdinaryEvent


def choose_nat : List Nat → Nat :=
  List.foldl (λ x acc => if x > acc then x else acc) 0

#check EnqueueChoice (ctx := ContextExample) choose_nat
#eval Prod.snd $ (EnqueueChoice (ctx := ContextExample) choose_nat ).action Machine4 ([1,5,3,2],4)
  (by
    simp only [ContextExample, EnqueueChoice, Profunctor.dimap, MQ3.Enqueue, newREvent', newREvent,
      OrdinaryREvent.toOrdinaryEvent, MQ3.enqueue_guard, MQ3.enqueue_action,
      REventSpec'.toREventSpec, EventSpec'.toEventSpec, EventSpec.to_Event, ge_iff_le, id_eq,
      Machine4, Prod.mk.eta, Machine3, List.orderedInsert_nil, List.length_cons, List.length_nil,
      zero_add, Nat.reduceLT, true_and]
    apply And.intro (Nat.zero_le 4) (Nat.le_succ 4)
  )


open Clocked

def EnqueueChoice' [DecidableEq α] (choose : List α → α): OrdinaryEvent (MQ3 α ctx) (List α × Prioritized.Prio) Unit :=
  let map_p {α' β' γ} (f : α' → β' ) (p : α'× γ):= (f p.1, p.2)
  newEvent'
  {

    guard m x := MQ3.Enqueue.guard m (map_p choose x)
    action m x grd :=(MQ3.Enqueue.action m (map_p choose x) grd).2
    safety mq x := MQ3.Enqueue.po.safety mq (map_p choose x)

  }

open Prioritized


def MQ3.PushForce [DecidableEq α] [Inhabited α]: OrdinaryEvent (MQ3 α ctx) (α × Prio) (Option (α × Prio)) :=
  newEvent
  {
    guard m x := m.queue.length ≤ ctx.maxCount ∧ ctx.minPrio ≤ x.2 ∧ x.2 ≤ ctx.maxPrio
    action m x hgrd :=
    by
      by_cases m.queue.length = ctx.maxCount
      case pos Hpos =>
        --let (o,m') := MQ3.Dequeue.action m ()
        let omq := (MQ3.Dequeue.action m ()
          (
            by
              simp only [Dequeue, newRDetEvent, OrdinaryRNDEvent.toOrdinaryNDEvent, ne_eq,
                EventSpec.to_Event]
              refine List.ne_nil_of_length_pos ?_
              rw[Hpos]
              exact ctx.prop_maxCount
          )
          )

        let (_,m'') := MQ3.Enqueue.action omq.2 x
          (
            by
              simp only [Enqueue, newREvent', newREvent, OrdinaryREvent.toOrdinaryEvent,
                REventSpec'.toREventSpec, EventSpec'.toEventSpec, EventSpec.to_Event, Prod.mk.eta]
              unfold enqueue_guard
              constructor
              ·
                unfold omq
                simp only [Dequeue, newRDetEvent, OrdinaryRNDEvent.toOrdinaryNDEvent, ne_eq,
                  EventSpec.to_Event, List.length_tail]
                rw[Hpos]
                refine Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp (ctx.prop_maxCount))
              exact hgrd.2
          )
        exact (omq.1,m'')
      case neg Hneg =>
        let (_,m') := MQ3.Enqueue.action m x
          (
            by
              simp only [Enqueue, newREvent', newREvent, OrdinaryREvent.toOrdinaryEvent,
                enqueue_guard, REventSpec'.toREventSpec, EventSpec'.toEventSpec, EventSpec.to_Event,
                Prod.mk.eta]
              apply And.intro (Nat.lt_of_le_of_ne hgrd.1 Hneg) hgrd.2
          )
        exact (Option.none, m')

    safety m x hinv hgrd :=
    by
      by_cases m.queue.length = ctx.maxCount
      case pos Hpos =>
        simp only [Hpos, ↓reduceDIte]
        let omq := MQ3.Dequeue.action m ()
          (
            by
              simp only [Dequeue, newRDetEvent, OrdinaryRNDEvent.toOrdinaryNDEvent, ne_eq,
                EventSpec.to_Event]
              refine List.ne_nil_of_length_pos ?_
              rw[Hpos]
              exact ctx.prop_maxCount
          )
        have hdequeue := MQ3.Dequeue.po.safety m () hinv
          (by
              simp only [Dequeue, newRDetEvent, OrdinaryRNDEvent.toOrdinaryNDEvent, ne_eq,
                EventSpec.to_Event]
              refine List.ne_nil_of_length_pos ?_
              rw[Hpos]
              exact ctx.prop_maxCount
          )
        exact MQ3.Enqueue.po.safety
          (omq).2 x hdequeue
            (
              by
                simp only [Enqueue, newREvent', newREvent, OrdinaryREvent.toOrdinaryEvent,
                  REventSpec'.toREventSpec, EventSpec'.toEventSpec, EventSpec.to_Event, Prod.mk.eta]
                unfold enqueue_guard
                constructor
                ·
                  unfold omq
                  simp only [Dequeue, newRDetEvent, OrdinaryRNDEvent.toOrdinaryNDEvent, ne_eq,
                    EventSpec.to_Event, List.length_tail]
                  rw[Hpos]
                  refine Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp (ctx.prop_maxCount))
                exact hgrd.2
            )
      case neg Hneg =>
        simp only [Hneg, ↓reduceDIte]
        exact MQ3.Enqueue.po.safety m x hinv
          (
            by
              simp only [Enqueue, newREvent', newREvent, OrdinaryREvent.toOrdinaryEvent,
                enqueue_guard, REventSpec'.toREventSpec, EventSpec'.toEventSpec, EventSpec.to_Event,
                Prod.mk.eta]
              apply And.intro (Nat.lt_of_le_of_ne hgrd.1 Hneg) hgrd.2
          )
  }


def MQ3.DequeueEnqueue [DecidableEq α] [Inhabited α] : OrdinaryEvent (MQ3 α ctx) (α × Prio) (α × Prio) :=
  Profunctor.dimap (λ x => ((),x)) (λ (x,_) => x) (Arrow.split MQ3.Dequeue.toOrdinaryEvent MQ3.Enqueue.toOrdinaryEvent)


def MQ3.PushForce' [DecidableEq α] [Inhabited α] : OrdinaryEvent (MQ3 α ctx) (α × Prio)
  (Option (α × Prio)) :=
  let DequeueEnqueue := Profunctor.dimap (λ x => ((),x)) (λ (y,_) => y)
    (Arrow.split MQ3.Dequeue.toOrdinaryEvent MQ3.Enqueue.toOrdinaryEvent)
  let pushforce_or_push := ArrowChoice.splitIn DequeueEnqueue MQ3.Enqueue.toOrdinaryEvent
  let decide_from_machine :=
    (λ (mq : (MQ3 α ctx)) x => if mq.queue.length = ctx.maxCount then Sum.inl x else Sum.inr x )

  (λ x => match x with |.inl l => Option.some l | .inr _ => Option.none)
  <$> (OrdinaryEvent.arrM decide_from_machine (>>>) pushforce_or_push)


-- conditions for which, MQ3.PushForce' guard is true.
theorem MQ3.PushForce'_grd [DecidableEq α] [Inhabited α] : ∀ x : α × Prio, ∀ m : MQ3 α ctx,
  ctx.minPrio ≤ x.2 ∧ x.2 ≤ ctx.maxPrio →
  Machine.invariant m → PushForce'.to_Event.guard m x := by
  intros x m hprio hinv
  simp only [MQ3.PushForce']
  simp only [ArrowChoice.splitIn,alt_Event]

  simp only [Functor.map,mapEvent,map_Event,Profunctor.dimap,OrdinaryEvent.arrM,_Event.arrM,
    Category.rcomp,Category.comp]
  simp only [OrdinaryRDetEvent.toOrdinaryEvent, OrdinaryREvent.toOrdinaryEvent, forall_const,
    true_and]
  by_cases  m.queue.length = ctx.maxCount
  case pos Hpos =>
    simp only [Hpos]
    simp only [↓reduceIte]
    simp only [Arrow.split,Dequeue]
    simp only [newRDetEvent, OrdinaryRNDEvent.toOrdinaryNDEvent, ne_eq, EventSpec.to_Event]
    constructor
    · simp only [Machine.invariant] at hinv
      refine List.ne_nil_of_length_pos ?_
      rw[Hpos]
      exact ctx.prop_maxCount
    · intro hgrd_dequeue
      have h : m.queue.tail.length = m.queue.length -1 := List.length_tail
      simp only [Enqueue,newREvent',newREvent,REventSpec'.toREventSpec]
      simp only [EventSpec.to_Event, EventSpec'.toEventSpec,enqueue_guard]
      constructor
      · rw[h,Hpos]
        refine Nat.sub_one_lt (Nat.ne_zero_iff_zero_lt.mpr ctx.prop_maxCount)
      · simp only [Machine.invariant] at hinv
        assumption
  case neg Hneg =>
    simp only [Hneg,reduceIte]
    simp only [Enqueue,newREvent',newREvent,REventSpec'.toREventSpec]
    simp only [EventSpec.to_Event, EventSpec'.toEventSpec]
    simp only [enqueue_guard]
    simp only [Machine.invariant] at hinv
    refine And.intro ?_ hprio
    refine Nat.lt_of_le_of_ne hinv.1 Hneg

  -- simp only [MQ3.PushForce', Category.rcomp, Category.comp, OrdinaryRDetEvent.toOrdinaryEvent,
  --       OrdinaryREvent.toOrdinaryEvent]
  -- simp only [OrdinaryEvent.arrM, _Event.arrM, newRDetEvent,
  --       OrdinaryRNDEvent.toOrdinaryNDEvent, ne_eq, EventSpec.to_Event, MQ3.Enqueue, newREvent',
  --       newREvent, OrdinaryREvent.toOrdinaryEvent, REventSpec'.toREventSpec, EventSpec'.toEventSpec,
  --       Arrow.split, ArrowChoice.splitIn, alt_Event]
  -- simp only [Functor.map, mapEvent, map_Event, Profunctor.dimap, forall_const, true_and]
  -- simp only [enqueue_guard]


def MQ3.PushForce₃  [DecidableEq α] [Inhabited α] : OrdinaryEvent (MQ3 α ctx) (α × Prio)
  (Option (α × Prio)) := {
    guard m x := ctx.minPrio ≤ x.2 ∧ x.2 ≤ ctx.maxPrio ∧ Machine.invariant m
    action m x hgrd := MQ3.PushForce'.action m x (MQ3.PushForce'_grd x m ⟨hgrd.1,hgrd.2.1⟩ hgrd.2.2)
    po := {
      safety m x := by

        intro hinv
        have hsafe := MQ3.PushForce'.po.safety m x hinv
        intro hgrd
        simp only at hgrd
        simp only
        have hgrd' := MQ3.PushForce'_grd x m ⟨hgrd.1,hgrd.2.1⟩ hgrd.2.2
        exact hsafe hgrd'
    }
  }


def ctx_ex : MQContext :=
  {
    maxCount := 2,
    prop_maxCount := by simp,
    minPrio := Prio.mk 1,
    maxPrio := Prio.mk 5,
    minMaxOrd := by simp
  }

def MExample : MQ3 Nat ctx_ex :=
  (MQ3.Init.to_InitEvent.init () (by simp only [MQ3.Init, newInitREvent'', newInitREvent,
    InitREvent.toInitEvent, InitREventSpec''.toInitREventSpec, InitEventSpec''.toInitEventSpec,
    InitEventSpec.to_InitEvent])).2

def MExample' : MQ3 Nat ctx_ex :=
  (MQ3.Enqueue.action MExample (3,4)
  (
    by
      simp only [ctx_ex, MQ3.Enqueue, newREvent', newREvent, OrdinaryREvent.toOrdinaryEvent,
        MQ3.enqueue_guard, REventSpec'.toREventSpec, EventSpec'.toEventSpec, EventSpec.to_Event,
        Prod.mk.eta, MExample, MQ3.Init, newInitREvent'', newInitREvent, InitREvent.toInitEvent,
        InitREventSpec''.toInitREventSpec, InitEventSpec''.toInitEventSpec,
        InitEventSpec.to_InitEvent, List.length_nil, Nat.zero_lt_succ, true_and]
      constructor
      repeat exact right_eq_inf.mp rfl
  )).2

def MExample'' : MQ3 Nat ctx_ex :=
  (MQ3.Enqueue.action MExample' (4,1)
  (
    by
      simp only [ctx_ex, MQ3.Enqueue, newREvent', newREvent, OrdinaryREvent.toOrdinaryEvent,
        MQ3.enqueue_guard, MQ3.enqueue_action, REventSpec'.toREventSpec, EventSpec'.toEventSpec,
        EventSpec.to_Event, ge_iff_le, Prod.mk.eta, MExample', MExample, MQ3.Init, newInitREvent'',
        newInitREvent, InitREvent.toInitEvent, InitREventSpec''.toInitREventSpec,
        InitEventSpec''.toInitEventSpec, InitEventSpec.to_InitEvent, List.orderedInsert_nil,
        List.length_cons, List.length_nil, zero_add, Nat.lt_add_one, true_and]
      constructor
      repeat exact right_eq_inf.mp rfl
  )).2


#eval MExample.queue
#eval MExample'.queue
#eval MExample''.queue

#eval (MQ3.DequeueEnqueue.action MExample'' ((2,2))
  (
    by
      simp only [ctx_ex, MExample'', MExample', MExample, MQ3.Init, newInitREvent'', newInitREvent,
        InitREvent.toInitEvent, InitREventSpec''.toInitREventSpec, InitEventSpec''.toInitEventSpec,
        InitEventSpec.to_InitEvent]
      simp only [MQ3.DequeueEnqueue, Arrow.split, OrdinaryRDetEvent.toOrdinaryEvent,
        OrdinaryREvent.toOrdinaryEvent]
      simp only [MQ3.Enqueue, newREvent', newREvent, OrdinaryREvent.toOrdinaryEvent,
        MQ3.enqueue_guard, MQ3.enqueue_action, REventSpec'.toREventSpec, EventSpec'.toEventSpec,
        EventSpec.to_Event, ge_iff_le, Prod.mk.eta, List.orderedInsert_nil, List.orderedInsert_cons]
      simp only [MQ3.Dequeue, newRDetEvent, OrdinaryRNDEvent.toOrdinaryNDEvent, ne_eq,
        EventSpec.to_Event]
      constructor
      · by_cases  ({ payload := 3, timestamp := 0, prio := 4 } : Message Nat) ≤ ({ payload := 4, timestamp := 0 + 1, prio := 1 } : Message Nat)
        case pos Hpos =>
          simp only [Hpos, ↓reduceIte, reduceCtorEq, not_false_eq_true]
        case neg Hneg =>
          simp only [Hneg, ↓reduceIte, reduceCtorEq, not_false_eq_true]
      · by_cases  ({ payload := 3, timestamp := 0, prio := 4 } : Message Nat) ≤ ({ payload := 4, timestamp := 0 + 1, prio := 1 } : Message Nat)
        case pos Hpos =>
          simp only [Hpos, ↓reduceIte, reduceCtorEq, not_false_eq_true, List.tail_cons,
            List.length_cons, List.length_nil, zero_add, Nat.lt_add_one, true_and, forall_const]
          apply And.intro (right_eq_inf.mp rfl) (right_eq_inf.mp rfl)
        case neg Hneg =>
          simp only [Hneg, ↓reduceIte, reduceCtorEq, not_false_eq_true, List.tail_cons,
            List.length_cons, List.length_nil, zero_add, Nat.lt_add_one, true_and, forall_const]
          apply And.intro (right_eq_inf.mp rfl) (right_eq_inf.mp rfl)
  )).2.queue

#eval! (MQ3.PushForce'.action MExample'' (2,2)
  (
    by
      simp only [MQ3.PushForce', Category.rcomp, Category.comp, OrdinaryRDetEvent.toOrdinaryEvent,
        OrdinaryREvent.toOrdinaryEvent]
      simp only [OrdinaryEvent.arrM, _Event.arrM, MQ3.Dequeue, newRDetEvent,
        OrdinaryRNDEvent.toOrdinaryNDEvent, ne_eq, EventSpec.to_Event, MQ3.Enqueue, newREvent',
        newREvent, OrdinaryREvent.toOrdinaryEvent, REventSpec'.toREventSpec, EventSpec'.toEventSpec,
        Arrow.split, ArrowChoice.splitIn, alt_Event]
      simp only [Functor.map, mapEvent, map_Event, Profunctor.dimap, forall_const, true_and]
      simp only [MExample'', MQ3.Enqueue, newREvent', newREvent, OrdinaryREvent.toOrdinaryEvent,
        MQ3.enqueue_action, REventSpec'.toREventSpec, EventSpec'.toEventSpec, EventSpec.to_Event,
        ge_iff_le, Prod.mk.eta, MExample', MExample, MQ3.Init, newInitREvent'', newInitREvent,
        InitREvent.toInitEvent, InitREventSpec''.toInitREventSpec, InitEventSpec''.toInitEventSpec,
        InitEventSpec.to_InitEvent, List.orderedInsert_nil, List.orderedInsert_cons]
      simp only [MQ3.enqueue_guard, List.length_tail]
      simp only [ctx_ex]
      have Hneg : ¬ ({ payload := 3, timestamp := 0, prio := 4 } ≤ ({ payload := 4, timestamp := 0 + 1, prio := 1 } : Message ℕ)) :=
        by
          simp only [LE.le,LT.lt,Message.sig]
          intro hf
          cases hf
          case inl hl => simp only [Nat.lt_eq] at hl ; contradiction
          case inr hr =>
            simp only [Message.mk.injEq, Message0.mk.injEq, Nat.reduceEqDiff, false_and] at hr

      simp only [Hneg, ↓reduceIte, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
        reduceCtorEq, not_false_eq_true, Nat.add_one_sub_one, Nat.lt_add_one, true_and,
        forall_const]
      exact And.intro (right_eq_inf.mp rfl) (right_eq_inf.mp rfl)
  )
  ).2.queue

#eval! (MQ3.PushForce'.action MExample'' (2,2)
(
    by
      simp only [MQ3.PushForce', Category.rcomp, Category.comp, OrdinaryRDetEvent.toOrdinaryEvent,
        OrdinaryREvent.toOrdinaryEvent]
      simp only [OrdinaryEvent.arrM, _Event.arrM, MQ3.Dequeue, newRDetEvent,
        OrdinaryRNDEvent.toOrdinaryNDEvent, ne_eq, EventSpec.to_Event, MQ3.Enqueue, newREvent',
        newREvent, OrdinaryREvent.toOrdinaryEvent, REventSpec'.toREventSpec, EventSpec'.toEventSpec,
        Arrow.split, ArrowChoice.splitIn, alt_Event]
      simp only [Functor.map, mapEvent, map_Event, Profunctor.dimap, forall_const, true_and]
      simp only [MExample'', MQ3.Enqueue, newREvent', newREvent, OrdinaryREvent.toOrdinaryEvent,
        MQ3.enqueue_action, REventSpec'.toREventSpec, EventSpec'.toEventSpec, EventSpec.to_Event,
        ge_iff_le, Prod.mk.eta, MExample', MExample, MQ3.Init, newInitREvent'', newInitREvent,
        InitREvent.toInitEvent, InitREventSpec''.toInitREventSpec, InitEventSpec''.toInitEventSpec,
        InitEventSpec.to_InitEvent, List.orderedInsert_nil, List.orderedInsert_cons]
      simp only [MQ3.enqueue_guard, List.length_tail]
      simp only [ctx_ex]
      have Hneg : ¬ ({ payload := 3, timestamp := 0, prio := 4 } ≤ ({ payload := 4, timestamp := 0 + 1, prio := 1 } : Message ℕ)) :=
        by
          simp only [LE.le,LT.lt,Message.sig]
          intro hf
          cases hf
          case inl hl => simp only [Nat.lt_eq] at hl ; contradiction
          case inr hr =>
            simp only [Message.mk.injEq, Message0.mk.injEq, Nat.reduceEqDiff, false_and] at hr

      simp only [Hneg, ↓reduceIte, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
        reduceCtorEq, not_false_eq_true, Nat.add_one_sub_one, Nat.lt_add_one, true_and,
        forall_const]
      exact And.intro (right_eq_inf.mp rfl) (right_eq_inf.mp rfl)
  )).1

end MQueue
