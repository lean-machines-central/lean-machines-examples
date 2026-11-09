import LeanMachinesExamples.MQueue.MQ2

import LeanMachines.Refinement.Strong.Basic
import LeanMachines.Refinement.Functional.NonDet.Det.Basic

namespace MQueue

open Bounded
open Prioritized
open Clocked

abbrev MessageSig := Prio × Clock

def Message.sig [DecidableEq α] (msg : Message α) : MessageSig := (msg.prio, msg.timestamp)

instance: LT MessageSig where
  lt := fun (p₁,c₁) (p₂,c₂) => (p₁ < p₂) ∨ (p₁ = p₂ ∧ c₁ < c₂)

instance: DecidableRel (α:=MessageSig) (·<·) :=
  fun (p₁, c₁) (p₂, c₂) => by
    simp
    unfold LT.lt
    simp only [instLTMessageSig]
    exact instDecidableOr

example: ((Prio.mk 2, Clock.mk 3) : MessageSig) < (Prio.mk 3, Clock.mk 2) := by
  unfold LT.lt
  simp only [instLTMessageSig, Nat.lt_add_one, Prio_lift_lt, Prio.mk.injEq, Nat.reduceEqDiff,
    false_and, or_false]

example: decide (((Prio.mk 2, Clock.mk 3) : MessageSig) < (Prio.mk 3, Clock.mk 2)) = true := rfl

theorem MessageSig_lt_prio (m₁ m₂ : MessageSig):
  m₁.1 < m₂.1 → m₁ < m₂ :=
by
  intro Hlt
  unfold LT.lt
  simp only [instLTMessageSig]
  left
  assumption

theorem MessageSig_lt_clk (m₁ m₂ : MessageSig):
  m₁.1 = m₂.1
  → m₁.2 < m₂.2
  → m₁ < m₂ :=
by
  intros Hple Hclt
  unfold LT.lt
  simp only [instLTMessageSig]
  right
  exact ⟨Hple, Hclt⟩


instance: LE MessageSig where
  le := fun m₁ m₂ => (m₁ < m₂) ∨ (m₁ = m₂)

example: ((Prio.mk 2, Clock.mk 3) : MessageSig) ≤ (Prio.mk 3, Clock.mk 2) := by
  simp only [LE.le, Prod.mk.injEq, Prio.mk.injEq, Nat.reduceEqDiff, Clock.mk.injEq,
    Nat.succ_ne_self, and_self, or_false]
  unfold LT.lt
  simp only [instLTMessageSig, Nat.lt_add_one, Prio_lift_lt, Prio.mk.injEq, Nat.reduceEqDiff,
    false_and, or_false]

instance: DecidableRel (α:=MessageSig) (·≤·) :=
  fun (p₁, c₁) (p₂, c₂) => by
    simp
    unfold LE.le
    simp only [instLEMessageSig, Prod.mk.injEq]
    exact instDecidableOr

instance: Preorder MessageSig where
  le_refl m := by
    unfold LE.le
    simp only [instLEMessageSig, or_true]

  le_trans m₁ m₂ m₃ := by
    cases m₁
    case mk p₁ c₁ =>
    cases m₂
    case mk p₂ c₂ =>
    cases m₃
    case mk p₃ c₃ =>
      intros H₁ H₂
      unfold LE.le at *
      simp only [instLEMessageSig, Prod.mk.injEq] at *
      cases H₁
      case inl Hlt₁ =>
        cases H₂
        case inl Hlt₂ =>
          left
          unfold LT.lt at *
          simp only [instLTMessageSig] at *
          cases Hlt₁
          case inl Hlt₁ =>
            cases Hlt₂
            case inl Hlt₂ =>
              left
              exact lt_trans Hlt₁ Hlt₂
            case inr Heq₂ =>
              left
              simp only [Heq₂] at Hlt₁
              assumption
          case inr Heq₁ =>
            cases Hlt₂
            case inl Hlt₂ =>
              left
              simp only [Heq₁]
              assumption
            case inr Heq₂ =>
              right
              simp only [Heq₁, Heq₂, true_and]
              apply lt_trans Heq₁.2 Heq₂.2
        case inr Heq₁ =>
          left
          rwa [← Heq₁.1, ← Heq₁.2]
      case inr Heq₁ =>
        cases H₂
        case inl Hlt₁ =>
          left
          simp only [Heq₁]
          assumption
        case inr Heq₂ =>
          right
          simp only [Heq₁, Heq₂, and_self]

  lt_iff_le_not_ge m₁ m₂ := by
    constructor
    case mp =>
      intros H
      cases m₁
      case mk p₁ c₁ =>
      cases m₂
      case mk p₂ c₂ =>
        unfold LE.le
        simp only [instLEMessageSig, Prod.mk.injEq, not_or, not_and]
        constructor
        case left =>
          left
          assumption
        case right =>
          unfold LT.lt at *
          simp only [instLTMessageSig, not_or, not_lt, not_and] at *
          cases H
          case inl H =>
            constructor
            case left =>
              constructor
              case left =>
                exact le_of_lt H
              case right =>
                intro Heq
                simp only [Heq, lt_self_iff_false] at H
            case right =>
              intro Heq
              simp only [Heq, lt_self_iff_false] at H
          case inr H =>
            obtain ⟨H₁,H₂⟩ := H
            constructor
            constructor
            · exact le_of_eq H₁
            · intro Heq
              exact le_of_lt H₂
            · intro H
              exact ne_of_gt H₂
    case mpr =>
      intro ⟨H₁,H₂⟩
      cases m₁
      case mk p₁ c₁ =>
      cases m₂
      case mk p₂ c₂ =>
        unfold LT.lt
        unfold LE.le at *
        simp only [instLEMessageSig, Prod.mk.injEq, not_or, not_and, instLTMessageSig] at *
        cases H₁
        case inl H₁ =>
          cases H₁
          case inl H₁ =>
            left
            assumption
          case inr H₁ =>
            right
            assumption
        case inr H₁ =>
          simp only [H₁, not_true_eq_false, imp_false, and_false] at H₂

instance: PartialOrder MessageSig where
  le_antisymm m₁ m₂ := by
    intros H₁ H₂
    cases m₁
    case mk p₁ c₁ =>
    cases m₂
    case mk p₂ c₂ =>
      unfold LE.le at H₁
      unfold LE.le at H₂
      simp only [Preorder.toLE, instPreorderMessageSig, instLEMessageSig, Prod.mk.injEq] at *
      cases H₁
      case inl H₁ =>
        cases H₂
        case inl H₂ =>
          unfold LT.lt at H₁
          unfold LT.lt at H₂
          simp only [instLTMessageSig] at *
          cases H₁
          case inl H₁ =>
            cases H₂
            case inl H₂ =>
              have Hcontra: ¬ (p₂ < p₁) := by exact not_lt_of_gt H₁
              contradiction
            case inr H₂ =>
              simp only [H₂, lt_self_iff_false] at H₁
          case inr H₁ =>
            cases H₂
            case inl H₂ =>
              simp only [H₁, lt_self_iff_false] at H₂
            case inr H₂ =>
              have H₁' := H₁.2
              have H₂' := H₂.2
              have Hcontra : ¬ (c₂ < c₁) := by exact not_lt_of_gt H₁'
              contradiction
        case inr H₂ =>
          simp only [H₂, and_self]
      case inr H₁ =>
        simp only [H₁, and_self]

theorem MessageSig.le_total (m₁ m₂ : MessageSig):
  m₁ ≤ m₂  ∨ m₂ ≤ m₁ :=
by
  simp only [LE.le]
  cases m₁ ; case mk p₁ c₁ =>
  cases m₂ ; case mk p₂ c₂ =>
    have Hptot := LinearOrder.le_total p₁ p₂
    have Hctot := LinearOrder.le_total c₁ c₂
    cases Hptot
    case inl Hple =>
      have Hple' : p₁ < p₂ ∨ p₁ = p₂ := by
        exact Decidable.lt_or_eq_of_le Hple
      cases Hple'
      case inl Hplt =>
        cases Hctot
        case inl Hcle =>
          have Hcle' : c₁ < c₂ ∨ c₁ = c₂ := by
            exact Decidable.lt_or_eq_of_le Hcle
          cases Hcle'
          case inl Hclt =>
            left ; left
            exact MessageSig_lt_prio (p₁, c₁) (p₂, c₂) Hplt
          case inr Hceq =>
            simp only [Hceq, Prod.mk.injEq, and_true]
            left
            left
            exact MessageSig_lt_prio (p₁, c₂) (p₂, c₂) Hplt
        case inr Hcle =>
          left
          left
          exact MessageSig_lt_prio (p₁, c₁) (p₂, c₂) Hplt
      case inr Hpeq =>
        simp only [Hpeq, Prod.mk.injEq, true_and]
        unfold LT.lt
        simp only [instLTMessageSig, lt_self_iff_false, true_and, false_or]
        cases Hctot
        case inl Hcle =>
          left
          exact Decidable.lt_or_eq_of_le Hcle
        case inr Hcle =>
          right
          exact Decidable.lt_or_eq_of_le Hcle
    case inr Hple =>
      have Hple' : p₂ < p₁ ∨ p₂ = p₁ := by
        exact Decidable.lt_or_eq_of_le Hple
      cases Hple'
      case inl Hplt =>
        cases Hctot
        case inl Hcle =>
          have Hcle' : c₁ < c₂ ∨ c₁ = c₂ := by
            exact Decidable.lt_or_eq_of_le Hcle
          cases Hcle'
          case inl Hclt =>
            right ; left
            exact MessageSig_lt_prio (p₂, c₂) (p₁, c₁) Hplt
          case inr Hceq =>
            simp only [Hceq, Prod.mk.injEq, and_true]
            right
            left
            exact MessageSig_lt_prio (p₂, c₂) (p₁, c₂) Hplt
        case inr Hcle =>
          right
          left
          exact MessageSig_lt_prio (p₂, c₂) (p₁, c₁) Hplt
      case inr Hpeq =>
        simp only [Hpeq, Prod.mk.injEq, true_and]
        unfold LT.lt
        simp only [instLTMessageSig, lt_self_iff_false, true_and, false_or]
        cases Hctot
        case inl Hcle =>
          left
          exact Decidable.lt_or_eq_of_le Hcle
        case inr Hcle =>
          right
          exact Decidable.lt_or_eq_of_le Hcle

instance: Min MessageSig where
  min := fun m₁ m₂ =>
    if m₁ ≤ m₂ then m₁ else m₂

instance: Max MessageSig where
  max := fun m₁ m₂ =>
    if m₁ < m₂ then m₂ else m₁

instance: LinearOrder MessageSig where
  le_total m₁ m₂ := by
    exact MessageSig.le_total m₁ m₂

  toDecidableLE m₁ m₂ := by
    --simp
    unfold LE.le
    simp only [Preorder.toLE, PartialOrder.toPreorder, instPartialOrderMessageSig,
      instPreorderMessageSig, instLEMessageSig]
    exact instDecidableOr

  min_def m₁ m₂ := by
    unfold Min.min
    simp only [instMinMessageSig, ite_eq_ite]

  max_def m₁ m₂ := by
    unfold Max.max
    simp only [instMaxMessageSig]
    unfold LE.le
    simp only [Preorder.toLE, PartialOrder.toPreorder, instPartialOrderMessageSig,
      instPreorderMessageSig, instLEMessageSig]
    split
    case isTrue H₁ =>
      simp only [H₁, true_or, ↓reduceIte]
    case isFalse H₁ =>
      simp only [H₁, false_or, right_eq_ite_iff, imp_self]
      -- split
      -- case isTrue H₂ =>
      --   assumption
      -- case isFalse H₂ =>
      --   rfl

  compare_eq_compareOfLessAndEq a b :=
  by
    simp only [compareOfLessAndEq]


theorem MessageSig.le_prio (m₁ m₂ : MessageSig):
  m₁ ≤ m₂ → m₁.1 ≤ m₂.1 :=
by
  intro Hle
  unfold LE.le at Hle
  simp only [instLEMessageSig] at Hle
  cases Hle
  case inl Hlt =>
    unfold LT.lt at Hlt
    simp only [instLTMessageSig] at Hlt
    cases Hlt
    case inl H => exact le_of_lt H
    case inr H => simp only [H, Std.le_refl]
  case inr Heq =>
    exact le_of_eq (congrArg Prod.fst Heq)

instance [DecidableEq α]: LT (Message α) where
  lt m₁ m₂ := m₁.sig < m₂.sig

theorem Message_lift_lt_prio [DecidableEq α] (m₁ m₂ : Message α):
  m₁.prio < m₂.prio
  → m₁ < m₂ :=
by
  intro H
  -- unfold LT.lt at *
  left
  exact H

theorem Message_lift_lt_ts [DecidableEq α] (m₁ m₂ : Message α):
  m₁.prio = m₂.prio
  → m₁.timestamp < m₂.timestamp
  → m₁ < m₂ :=
by
  intro Hp Hts
  --unfold LT.lt at *
  right
  exact ⟨Hp, Hts⟩

theorem Message_lt_trans [DecidableEq α] (m₁ m₂ m₃ : Message α):
  m₁ < m₂ → m₂ < m₃
  → m₁ < m₃ :=
by
  intros H₁ H₂
  unfold LT.lt at *
  simp only [instLTMessage, gt_iff_lt] at *
  cases H₁
  case inl H₁ =>
    cases H₂
    case inl H₂ =>
      left
      apply lt_trans H₁ H₂
    case inr H₂ =>
      simp only [H₂] at H₁
      left
      assumption
  case inr H₁ =>
    cases H₂
    case inl H₂ =>
      obtain ⟨H₁, H₁'⟩ := H₁
      rw [←H₁] at H₂
      left
      assumption
    case inr H₂ =>
      right
      obtain ⟨H₁, H₁'⟩ := H₁
      obtain ⟨H₂, H₂'⟩ := H₂
      simp only [H₁, H₂, true_and]
      apply lt_trans H₁' H₂'

instance [DecidableEq α]: LE (Message α) where
  le m₁ m₂ := m₁ < m₂ ∨ m₁ = m₂

instance [DecidableEq α]: Preorder (Message α) where
  le_refl m := by simp only [LE.le, or_true]

  le_trans m₁ m₂ m₃ := by
    simp only [LE.le]
    intros H₁ H₂
    cases H₁
    case inl H₁ =>
      cases H₂
      case inl H₂ =>
        left
        exact Message_lt_trans m₁ m₂ m₃ H₁ H₂
      case inr H₂ =>
        left
        exact lt_of_lt_of_eq H₁ H₂
    case inr H₁ =>
      cases H₂
      case inl H₂ =>
        left
        exact lt_of_eq_of_lt H₁ H₂
      case inr H₂ =>
        right
        simp only [H₁, H₂]

  lt_iff_le_not_ge m₁ m₂ := by
    simp only [LE.le, not_or]
    constructor
    case mp =>
      intro H
      constructor
      · left ; assumption
      · constructor
        · intro H'
          unfold LT.lt at *
          simp only [instLTMessage, gt_iff_lt] at *
          cases H
          case _ H =>
            cases H'
            case _ H' =>
              have H'' : ¬ (m₂.prio < m₁.prio) := by
                exact not_lt_of_gt H
              contradiction
            case _ H' =>
              simp only [H', lt_self_iff_false] at H
          case _ H =>
            obtain ⟨H₁,H₂⟩ := H
            cases H'
            case _ H' =>
              rw [←H₁] at H'
              exact (lt_self_iff_false m₁.prio).mp H'
            case _ H' =>
              simp only [H₁, true_and] at H'
              have H'' : ¬ (m₂.timestamp < m₁.timestamp) := by
                exact not_lt_of_gt H₂
              contradiction
        · intro Heq
          rw [Heq] at H
          unfold LT.lt at H
          simp only [instLTMessage, gt_iff_lt, lt_self_iff_false] at H
    case mpr =>
      intro ⟨H₁, H₂, H₃⟩
      cases H₁
      case inl H₁ =>
        assumption
      case inr H₁ =>
        exact False.elim (H₃ (id (Eq.symm H₁)))

instance [DecidableEq α]: PartialOrder (Message α) where
  le_antisymm m₁ m₂ := by
    intros H₁ H₂
    simp only [LE.le] at *
    cases H₁
    case inl H₁ =>
      cases H₂
      case inl H₂ =>
        unfold LT.lt at *
        simp only [instLTMessage, gt_iff_lt] at *
        cases H₁
        case inl H₁ =>
          cases H₂
          case inl H₂ =>
            have Hcontra: ¬ (m₁.prio < m₂.prio) := by
              exact not_lt_of_gt H₂
            contradiction
          case inr H₂ =>
            simp only [H₂.1, lt_self_iff_false] at H₁
        case inr H₁ =>
          obtain ⟨H₁,H₁'⟩ := H₁
          cases H₂
          case _ H₂ =>
            simp only [H₁, lt_self_iff_false] at H₂
          case _ H₂ =>
            simp only [H₁, true_and] at H₂
            have Hcontra: ¬ (m₂.timestamp < m₁.timestamp) := by
              exact not_lt_of_gt H₁'
            contradiction
      case inr H₂ =>
        simp only [H₂]
    case inr H₁ =>
      simp only [H₁]

-- Remark : messages do not form a linear order since payload are not observed
-- (the order is not total)

instance Message.instDecidableLT [DecidableEq α] : DecidableRel (α := Message α) (·<·) :=
  fun m₁ m₂ ↦  by
    simp
    unfold LT.lt
    simp only [instLTMessage, gt_iff_lt]
    apply instDecidableRelMessageSigLt

instance Message.instDecidableLE [DecidableEq α] : DecidableRel (α := Message α) (·≤·) :=
  fun m₁ m₂ ↦  by
    simp
    unfold LE.le
    simp only [instLEMessage]
    exact instDecidableOr

theorem Message.sigLT [DecidableEq α] (m₁ m₂ : Message α):
  m₁ < m₂ → m₁.sig < m₂.sig :=
by
  intro H
  exact H

theorem Message.sigLE [DecidableEq α] (m₁ m₂ : Message α):
  m₁ ≤ m₂ → m₁.sig ≤ m₂.sig :=
by
  intro Hle
  unfold LE.le at *
  simp only [instLEMessage] at Hle
  simp only [instLEMessageSig]
  cases Hle
  case inl Hlt =>
    left
    exact Hlt
  case inr Heq =>
    right
    exact congrArg sig Heq

theorem Message.sigLTconv [DecidableEq α] (m₁ m₂ : Message α):
  m₁.sig < m₂.sig → m₁ < m₂ :=
by
  intro H
  exact H

structure MQ3 (α : Type 0) [instDec: DecidableEq α] (ctx : MQContext)
    extends MQ2 α ctx where



@[simp]
def MQ3.lift [DecidableEq α] (mq : MQ3 α ctx) : MQ2 α ctx :=
  mq.toMQ2

@[simp]
def MQ3.sigs [DecidableEq α] (mq : MQ3 α ctx) : List MessageSig :=
  List.map Message.sig mq.queue

theorem MQ3.not_sig_not_elem [DecidableEq α] (mq : MQ3 α ctx) (msg : Message α):
  msg.sig ∉ mq.sigs → msg ∉ mq.queue :=
by
  simp
  intros Hsig Hmsg
  have Hsig' := Hsig msg Hmsg
  contradiction


instance [instDec: DecidableEq α]: Machine MQContext (MQ3 α (instDec:=instDec) ctx) where
  context := ctx
  invariant mq := mq.queue.length ≤ ctx.maxCount
                  ∧ (∀ msg ∈ mq.queue, msg.timestamp < mq.clock)
                  ∧ (∀ msg₁ ∈ mq.queue, ∀ msg₂ ∈ mq.queue, msg₁.timestamp = msg₂.timestamp ↔ msg₁ = msg₂)
                  ∧ (∀ msg ∈ mq.queue, ctx.minPrio ≤ msg.prio ∧ msg.prio ≤ ctx.maxPrio)
                  ∧ mq.queue.Nodup
                  -- ∧ mq.sigs.SortedGE
                  ∧ mq.sigs.Pairwise (·≥·)

  default := { queue := [], clock := 0}

theorem MQ3.clock_free [DecidableEq α] (mq : MQ3 α ctx):
  Machine.invariant mq → ∀ x, ∀ p, ⟨⟨x, mq.clock⟩, p⟩ ∉ mq.messages :=
by
  simp only [Machine.invariant, ge_iff_le, sigs, MQ2.messages, List.mem_toFinset, and_imp]
  intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hinv₆ x p Hin
  have Hinv₂' := Hinv₂ ⟨⟨x, mq.clock⟩, p⟩ Hin
  simp only [lt_self_iff_false] at Hinv₂' -- contradiction


theorem List_perm_Nodup (xs ys : List α):
  xs.Perm ys
  → xs.Nodup
  → ys.Nodup :=
by
  intros H₁ H₂
  exact List.Perm.nodup H₁ H₂

/-
theorem List_perm_length (xs ys : List α):
  xs.Perm ys
  → xs.length = ys.length :=
by
  intro H
  exact List.Perm.length_eq H
-/

/- Remark : Strong refinement is not possible because equality of
abstract state is too strong a requirement
(one cannot recover the initial - arbibrary - ordering of the
abstract event queue).

Functional refinement is also not possible because one cannot
"reinvent" the order at the abstract level when lifting the concrete state
-/
instance [instDec: DecidableEq α] : Refinement (MQ2 α ctx) (MQ3 α ctx) where

  refine (amq : MQ2 α ctx) (mq : MQ3 α ctx) :=
    mq.queue.Perm amq.queue
    ∧ mq.clock = amq.clock

  refine_safe (amq : MQ2 α ctx) (mq : MQ3 α ctx) := by
    simp only [Machine.invariant, ge_iff_le, MQ3.sigs, and_imp]
    intro Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hinv₆ Href₁ Href₂
    constructor
    · have Hlen : mq.queue.length = amq.queue.length := by
        exact List.Perm.length_eq Href₁
      exact le_of_eq_of_le (id (Eq.symm Hlen)) Hinv₁
    constructor
    · intros msg Hmsg
      simp only [← Href₂]
      have Hin : msg ∈ mq.queue := by
        exact (List.Perm.mem_iff (id (List.Perm.symm Href₁))).mp Hmsg
      exact Hinv₂ msg Hin
    constructor
    · intros msg₁ Hmsg₁ msg₂ Hmsg₂
      have Hin₁ : msg₁ ∈ mq.queue := by
        exact (List.Perm.mem_iff (id (List.Perm.symm Href₁))).mp Hmsg₁
      have Hin₂ : msg₂ ∈ mq.queue := by
        exact (List.Perm.mem_iff (id (List.Perm.symm Href₁))).mp Hmsg₂
      exact Hinv₃ msg₁ Hin₁ msg₂ Hin₂
    constructor
    · intros msg Hmsg
      have Hin : msg ∈ mq.queue := by
        exact (List.Perm.mem_iff (id (List.Perm.symm Href₁))).mp Hmsg
      exact Hinv₄ msg Hin
    · exact List_perm_Nodup mq.queue amq.queue Href₁ Hinv₅

  /- Cannot lift : don't know how to restore the MQ2 ordering of messages
  lift := MQ3.lift
  lift_safe mq := by
    simp? [Machine.invariant]
    intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hinv₆
    simp? [*]
    constructor
    · apply Hinv₂
    constructor
    · apply Hinv₃
    · apply Hinv₄
  -/

def MQ3.Init [instDec: DecidableEq α] : InitREvent (MQ2 α ctx) (MQ3 α ctx) Unit Unit :=
  newInitREvent'' MQ2.Init.toInitEvent {
    init _ := { queue := [], clock := 0}
    safety _ := by
      simp only [Machine.invariant, List.length_nil, Nat.zero_le, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, List.nodup_nil, sigs, List.map_nil, true_and]
      exact List.Pairwise.nil
    strengthening _ := by simp only [InitREvent.toInitEvent, MQ2.Init, newInitREvent'',
      newInitREvent, InitREventSpec''.toInitREventSpec, InitEventSpec''.toInitEventSpec,
      InitEventSpec.to_InitEvent]
    simulation _ := by simp only [Refinement.refine, MQ2.Init, newInitREvent'', newInitREvent,
      InitREvent.toInitEvent, InitREventSpec''.toInitREventSpec, InitEventSpec''.toInitEventSpec,
      InitEventSpec.to_InitEvent, List.Perm.refl, and_self]
  }

@[local simp]
def MQ3.enqueue_guard [DecidableEq α] (mq : MQ3 α ctx) (params : α × Prio) : Prop :=
  mq.queue.length < ctx.maxCount
  ∧ ctx.minPrio ≤ params.2 ∧ params.2 ≤ ctx.maxPrio

theorem MQ3.enqueue_guard_strength [DecidableEq α] (mq : MQ3 α ctx) (params : α × Prio):
  MQ3.enqueue_guard mq params → MQ2.Enqueue.guard mq.lift params :=
by
  simp [MQ2.Enqueue, MQ3.enqueue_guard]

@[local simp]
def MQ3.enqueue_action [DecidableEq α] (mq : MQ3 α ctx) (params : α × Prio) : MQ3 α ctx :=
  { queue := mq.queue.orderedInsert (·≥·) ⟨⟨params.1, mq.clock⟩, params.2⟩,
                  clock := mq.clock + 1 }

-- theorem insertionSorted_Sorted (R : α → α → Prop) [DecidableRel R] [IsTotal α R] [IsTrans α R] (xs : List α):
--   xs.Sorted R → (xs.orderedInsert R x).Sorted R :=
-- by
--   intro Hsort
--   refine List.Sorted.orderedInsert x xs Hsort

theorem insertion_Map [DecidableEq α] (mqueue : List (Message α)) (x : Message α):
  x.sig ∉ List.map Message.sig mqueue
  → List.map Message.sig (mqueue.orderedInsert (·≥·) x) = (List.map Message.sig mqueue).orderedInsert (·≥·) x.sig :=
by
  intro Hnotin
  refine
    List.map_orderedInsert (fun x1 x2 => x1 ≥ x2) (fun x1 x2 => x1 ≥ x2) Message.sig mqueue x ?_ ?_
  case _ =>
    intro ms Hms
    constructor
    case mp =>
      simp
      intro H
      exact Message.sigLE x ms H
    case mpr =>
      simp
      have Hin : ms.sig ∈ List.map Message.sig mqueue := by
        exact List.mem_map_of_mem Hms
      have Hneq : ms.sig ≠ x.sig := by
        exact ne_of_mem_of_not_mem Hin Hnotin
      unfold LE.le
      simp only [instLEMessageSig, instLEMessage]
      intro Hsig
      cases Hsig
      case inl Hlt =>
        left
        exact Hlt
      case inr Heqs =>
        rw [Heqs] at Hneq
        contradiction
  case _ =>
    intro ms Hms
    simp
    constructor
    case mp =>
      intro H
      exact Message.sigLE ms x H
    case mpr =>
      have Hin : ms.sig ∈ List.map Message.sig mqueue := by
        exact List.mem_map_of_mem Hms
      have Hneq : ms.sig ≠ x.sig := by
        exact ne_of_mem_of_not_mem Hin Hnotin
      unfold LE.le
      simp only [instLEMessageSig, instLEMessage]
      intro Hsig
      cases Hsig
      case inl Hlt =>
        left
        exact Hlt
      case inr Heqs =>
        rw [Heqs] at Hneq
        contradiction

theorem MessageSig_orderedInsert_Sorted (sigs : List MessageSig):
  sigs.Pairwise (·≥·)
  → (sigs.orderedInsert (·≥·) x).Pairwise (·≥·) :=
by
  intro H
  exact List.Pairwise.orderedInsert x sigs H
  -- exact insertionSorted_Sorted (fun x1 x2 => x1 ≥ x2) sigs H

-- theorem MessageSig_orderedInsert_Sorted' (sigs : List MessageSig):
--   sigs.SortedGE
--   → (sigs.orderedInsert (·≥·) x).SortedGE :=
-- by
--   intro H
--   apply List.sortedGE_iff_pairwise.mpr
--   have H' := List.sortedGE_iff_pairwise.mp H
--   exact MessageSig_orderedInsert_Sorted sigs H'


theorem Sorted_NotIn (R : α → α → Prop) [DecidableRel R] (x y : α) (xs : List α):
  y ≠ x → y ∉ xs → y ∉ List.orderedInsert R x xs :=
by
  intros Hneq Hnotin
  rw [@List.mem_orderedInsert]
  intro Hcontra
  cases Hcontra <;> contradiction

theorem Sorted_Nodup [DecidableEq α] (R : α → α → Prop) [DecidableRel R] (x : α) (xs : List α):
  xs.Nodup → x ∉ xs → (List.orderedInsert R x xs).Nodup :=
by
  induction xs
  case nil => simp
  case cons y xs Hind =>
    simp
    intros Hy Hnd Hneq Hni
    split
    case isTrue HR =>
      simp only [List.nodup_cons, List.mem_cons, Hneq, Hni, or_self, not_false_eq_true, Hy, Hnd,
        and_self]
    case isFalse HR =>
      simp
      simp only [not_false_eq_true, and_true, Hy, Hnd, Hni, Hind]
      intro Heq
      simp only [Heq, not_true_eq_false] at Hneq

def MQ3.Enqueue [DecidableEq α]: OrdinaryREvent (MQ2 α ctx) (MQ3 α ctx) (α × Prio) Unit :=
  newREvent' MQ2.Enqueue.toOrdinaryEvent {
    guard := MQ3.enqueue_guard

    action mq ps _ := MQ3.enqueue_action mq ps

    safety := fun mq (x, px) => by
      intro Hinv Hgrd
      have Hclk := MQ3.clock_free mq Hinv
      revert Hgrd Hinv
      simp only [Machine.invariant, ge_iff_le, sigs, enqueue_guard, enqueue_action,
        List.mem_orderedInsert, forall_eq_or_imp, true_and, and_imp]
      intro Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hinv₆ Hgrd₁ Hgrd₂ Hgrd₃
      constructor
      · simp only [List.orderedInsert_length]
        exact Hgrd₁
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
        · intro Hclk'
          exact
            (Message.timestamp_ax { payload := x, timestamp := mq.clock, prio := px } msg).mpr Hclk'
        · intro Hmsg'
          simp only [← Hmsg']
      · intros msg Hmsg
        constructor
        · constructor
          · intro Hclk'
            exact
              (Message.timestamp_ax msg { payload := x, timestamp := mq.clock, prio := px }).mpr
                Hclk'
          · intro Hmsg'
            simp only [Hmsg']
        · intros msg' Hmsg'
          exact Hinv₃ msg Hmsg msg' Hmsg'
      constructor
      constructor
      · exact ⟨Hgrd₂, Hgrd₃⟩
      · intros msg Hmsg
        exact Hinv₄ msg Hmsg
      constructor
      · have Hni : { payload := x, timestamp := mq.clock, prio := px } ∉ mq.messages := by
            exact Hclk x px
        have Hnotin : { payload := x, timestamp := mq.clock, prio := px } ∉ mq.queue := by
          rw [← @List.mem_toFinset]
          exact Hclk x px
        apply Sorted_Nodup <;> assumption
      · rw [insertion_Map]
        · exact MessageSig_orderedInsert_Sorted (List.map Message.sig mq.queue) Hinv₆
        · have Hdiff : ∀ msg : Message α, msg.timestamp = mq.clock → msg.sig ∉ mq.sigs := by
            intros msg Hmsg
            simp
            intro msg' Hmsg'
            have Hinv₂' := Hinv₂ msg' Hmsg'
            simp only [Message.sig, Prod.mk.injEq, not_and]
            intro Hp
            rw [Hmsg]
            intro Hcontra
            simp only [Hcontra, lt_self_iff_false] at Hinv₂'
          apply Hdiff
          simp

    lift_in := fun (x, px) => (x, px)

    strengthening := fun mq (x, px) => by
      simp only [Machine.invariant, ge_iff_le, sigs, enqueue_guard, Refinement.refine,
        OrdinaryREvent.toOrdinaryEvent, MQ2.Enqueue, newFREvent', newFREvent, newREvent,
        FREventSpec'.toFREventSpec, EventSpec'.toEventSpec, FREventSpec.toREventSpec,
        EventSpec.to_Event, Prod.mk.eta, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hinv₆ Hgrd₁ Hgrd₂ Hgrd₃ amq Href₁ Href₂
      constructor
      · have Hlen : mq.queue.length = amq.queue.length := by
          exact List.Perm.length_eq Href₁
        rw [←Hlen]
        exact Hgrd₁
      · exact ⟨Hgrd₂, Hgrd₃⟩

    simulation := fun mq (x, px) => by
      simp only [Machine.invariant, ge_iff_le, sigs, enqueue_guard, Refinement.refine,
        enqueue_action, MQ2.Enqueue, newFREvent', newFREvent, newREvent,
        OrdinaryREvent.toOrdinaryEvent, FREventSpec'.toFREventSpec, EventSpec'.toEventSpec,
        FREventSpec.toREventSpec, EventSpec.to_Event, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hinv₆ Hgrd₁ Hgrd₂ Hgrd₃ amq Href₁ Href₂
      constructor
      · rw [←Href₂]
        apply List.Perm.trans (l₂:=({ payload := x, timestamp := mq.clock, prio := px } :: mq.queue))
        · apply List.perm_orderedInsert
        · exact List.Perm.cons { payload := x, timestamp := mq.clock, prio := px } Href₁

      · simp only [Href₂]
  }

def MQ3.priorities [DecidableEq α] (mq : MQ3 α ctx) : Finset Prio :=
  mq.queue.foldl (fun ps msg => ps ∪ {msg.prio}) ∅

theorem MQ3.lift_Prios [DecidableEq α] (mq : MQ3 α ctx):
  mq.lift.priorities = mq.priorities :=
by
  simp only [MQ2.priorities, Finset.union_singleton, lift, priorities]

theorem MQ3_prios_in [DecidableEq α] (mq : MQ3 α ctx):
  ∀ msg ∈ mq.messages, msg.prio ∈ mq.priorities :=
by
  have H := MQ2_prios_in mq.lift
  rw [MQ3.lift_Prios] at H
  exact H

theorem MQ3.queue_in [DecidableEq α] (mq : MQ3 α ctx) (msg : Message α):
  msg ∈ mq.queue ↔ msg ∈ mq.lift.queue :=
by
  exact Eq.to_iff rfl

def MQ3.maxPrio [DecidableEq α] (mq : MQ3 α ctx) : Prio :=
  mq.lift.maxPrio

theorem MQ3.maxPrio_max [DecidableEq α] (mq : MQ3 α ctx) :
  ∀ msg ∈ mq.queue, msg.prio ≤ mq.maxPrio :=
by
  have H : ∀ msg ∈ mq.lift.queue, msg.prio ≤ mq.lift.maxPrio := by
    intros msg Hmsg
    exact MQ2.maxPrio_max mq.lift msg Hmsg
  intros msg Hmsg
  exact H msg Hmsg

theorem MQ3.maxPrio_in [DecidableEq α] (mq : MQ3 α ctx):
  Finset.Nonempty mq.priorities
  → mq.maxPrio ∈ mq.priorities :=
by
  rw [← @lift_Prios]
  apply MQ2.maxPrio_in

theorem MQ3.msgEx [DecidableEq α] (mq : MQ3 α ctx):
  ∀ prio ∈ mq.priorities, ∃ msg ∈ mq.messages, msg.prio = prio :=
by
  rw [← @lift_Prios, ← @lift_Messages]
  apply MQ2.msgEx mq.lift

theorem MQ3.maxElemEx [DecidableEq α] (mq : MQ3 α ctx):
  mq.queue ≠ []
  → ∃ msg ∈ mq.queue, msg.prio = mq.maxPrio :=
by
  intro Hne
  have Hlift := MQ2.maxElemEx mq.lift
  simp only [lift, ne_eq] at Hlift
  have Hlift' := Hlift Hne
  obtain ⟨msg, Hmsg, Hprio⟩ := Hlift'
  exists msg

def errMessage {α : Type} [DecidableEq α] [Inhabited α] : Message α :=
  {timestamp := Clock.mk 0, prio := Prio.mk 0, payload := default}

theorem List_Nodeup_tail (xs : List α):
  xs.Nodup → xs.tail.Nodup :=
by
  intro Hxs
  cases xs
  case nil => simp
  case cons x xs =>
    simp only [List.nodup_cons] at Hxs
    simp only [List.tail_cons, Hxs]

theorem List_Perm_in (xs ys : List α):
  xs.Perm ys
  → ∀ x ∈ xs, x ∈ ys :=
by
  intros H x Hxs
  exact (List.Perm.mem_iff H).mp Hxs

theorem List_mem_not_head:
  x ≠ y → x ∈ y :: xs → x ∈ xs :=
by
  intros H₁ H₂
  exact List.mem_of_ne_of_mem H₁ H₂


def MQ3.Dequeue [DecidableEq α] [Inhabited α]: OrdinaryRDetEvent (MQ2 α ctx) (MQ3 α ctx) Unit (α × Prio) :=
  newRDetEvent MQ2.Dequeue.toOrdinaryNDEvent {
    lift_in := id
    lift_out := id
    guard (mq : MQ3 α ctx) _ := mq.queue ≠ []

    action (mq : MQ3 α ctx) x  grd :=
      let msg := mq.queue.head grd
      ((msg.payload, msg.prio), {mq with queue := mq.queue.tail})

    safety mq _ := by
      simp only [Machine.invariant, ge_iff_le, sigs, ne_eq, List.length_tail, Nat.sub_le_iff_le_add,
        List.map_tail, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hinv₆ Hgrd
      constructor
      · exact Nat.le_add_right_of_le Hinv₁
      constructor
      · intros msg Hmsg
        have Hmsg': msg ∈ mq.queue := by
          exact List.mem_of_mem_tail Hmsg
        exact Hinv₂ msg Hmsg'
      constructor
      · intros msg₁ Hmsg₁ msg₂ Hmsg₂
        apply Hinv₃
        · exact List.mem_of_mem_tail Hmsg₁
        · exact List.mem_of_mem_tail Hmsg₂
      constructor
      · intros msg Hmsg
        apply Hinv₄ ; exact List.mem_of_mem_tail Hmsg
      constructor
      · exact List_Nodeup_tail mq.queue Hinv₅
      · exact List.Pairwise.tail Hinv₆

    strengthening mq _ := by
      simp only [Machine.invariant, ge_iff_le, sigs, ne_eq, Refinement.refine,
        OrdinaryRNDEvent.toOrdinaryNDEvent, MQ2.Dequeue, newFRNDEvent, newRNDEvent,
        FRNDEventSpec.toRNDEventSpec, NDEventSpec.to_NDEvent, id_eq, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hinv₆ Hgrd amq Href₁ Href₂ Hamq
      simp only [Hamq, List.perm_nil] at Href₁
      contradiction

    simulation mq _ := by
      simp only [Machine.invariant, ge_iff_le, sigs, ne_eq, Refinement.refine,
        OrdinaryRNDEvent.toOrdinaryNDEvent, MQ2.Dequeue, newFRNDEvent, newRNDEvent,
        FRNDEventSpec.toRNDEventSpec, NDEventSpec.to_NDEvent, id_eq, and_imp]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hinv₆ Hgrd amq Href₁ Href₂
      exists {clock := amq.clock, queue := amq.queue.erase (mq.queue.head Hgrd)}
      have Hmq: mq.queue = (mq.queue.head Hgrd) :: mq.queue.tail := by
          exact Eq.symm (List.cons_head_tail Hgrd)
      constructor
      · have Hhead: mq.queue.head Hgrd ∈ mq.queue := by
          exact List.head_mem Hgrd
        have Hhead': mq.queue.head Hgrd ∈ amq.queue := by
          exact List_Perm_in mq.queue amq.queue Href₁ (mq.queue.head Hgrd) Hhead
        exists mq.queue.head Hgrd
        simp only [Hhead', true_and]
        intros msg Hmsg Hmsg'
        have H₁: (mq.queue.head Hgrd).prio = (mq.queue.head Hgrd).sig.1 := by
          rfl
        rw [H₁]
        have Hsig: msg.sig ∈ List.map Message.sig mq.queue := by
          refine List.mem_map_of_mem ?_
          exact List_Perm_in amq.queue mq.queue (id (List.Perm.symm Href₁)) msg Hmsg
        have Hmsg'' : msg ∈ mq.queue := by
          exact List_Perm_in amq.queue mq.queue (id (List.Perm.symm Href₁)) msg Hmsg
        have Hsort :  List.Pairwise (·≥·) (List.map Message.sig ((mq.queue.head Hgrd) :: mq.queue.tail)) := by
          rw [← Hmq]
          exact Hinv₆
        have Hmsg''': msg ∈ mq.queue.tail := by
          apply List.mem_of_ne_of_mem (y:=mq.queue.head Hgrd)
          · exact Hmsg'
          · rw [←Hmq]
            exact Hmsg''
        have Hsup: msg.sig ≤ (mq.queue.head Hgrd).sig := by
          apply List.rel_of_pairwise_cons Hsort
          exact List.mem_map_of_mem Hmsg'''
          -- apply List.rel_of_sorted_cons Hsort
          -- exact List.mem_map_of_mem Hmsg'''
        have Hp: msg.prio = msg.sig.1 := rfl
        rw [Hp]
        exact MessageSig.le_prio msg.sig (mq.queue.head Hgrd).sig Hsup
      constructor
      · simp
        have Hmq': mq.queue.tail = mq.queue.erase (mq.queue.head Hgrd) := by
          have Hmq'' : ((mq.queue.head Hgrd) :: mq.queue.tail).erase (mq.queue.head Hgrd)
                       = mq.queue.tail := by
            exact List.erase_cons_head (mq.queue.head Hgrd) mq.queue.tail
          rw [←Hmq'']
          rw [←Hmq]
        rw [Hmq']
        exact List.Perm.erase (mq.queue.head Hgrd) Href₁
      · simp only [Href₂]
  }

-- theorem List_filter_sorted (xs : List α):
--   List.Sorted comp xs
--   → List.Sorted comp (xs.filter pred?) :=
-- by
--   intro Hsort
--   exact List.Sorted.filter pred? Hsort

theorem List_filter_map (xs : List α) (f : α → β) (fpred? : α → Bool) (gpred? : β → Bool)
  (Heq: ∀ x, fpred? x = gpred? (f x)):
  List.map f (List.filter fpred? xs)
  = List.filter gpred? (List.map f xs) :=
by
  induction xs
  case nil => simp
  case cons x xs Hind =>
    simp
    rw [@List.filter_cons]
    split
    case isTrue Htrue =>
      simp
      rw [Hind]
      rw [@List.filter_cons]
      have Htrue' : gpred? (f x) = true := by
        simp only [← Heq, Htrue]
      simp only [Htrue', ↓reduceIte]
    case isFalse Hfalse =>
      rw [Hind]
      rw [@List.filter_cons]
      have Hfalse': gpred? (f x) = false := by
        simp only [← Heq, Hfalse]
      simp only [Hfalse', Bool.false_eq_true, ↓reduceIte]

theorem List_filter_pred (xs : List α) (pred? : α → Bool):
  ∀ x ∈ xs.filter pred?, pred? x = true :=
by exact fun x a => List.of_mem_filter a

def MQ3.Discard [DecidableEq α] : OrdinaryRDetEvent (MQ2 α ctx) (MQ3 α ctx) Prio (List (Message α)) Unit (Finset (Message α)) :=
  newRDetEvent MQ2.Discard.toOrdinaryNDEvent {
    lift_in x := ()
    lift_out msgs := msgs.toFinset
    guard mq prio := mq.queue.length > 0 ∧ ∃ msg ∈ mq.queue, msg.prio < prio
    action := fun mq prio grd =>
      let mq' := { mq with queue := mq.queue.filter (fun msg => msg.prio ≥ prio), clock := mq.clock}
      (mq.queue.filter (fun msg => msg.prio < prio), mq')

    safety mq := fun prio => by
      simp only [Machine.invariant, ge_iff_le, sigs, gt_iff_lt, List.mem_filter, decide_eq_true_eq,
        and_imp, forall_exists_index]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hinv₆ Hgrd₁ msg Hmsg Hprio
      constructor
      · have H: (List.filter (fun msg => decide (prio ≤ msg.prio)) mq.queue).length
                ≤ mq.queue.length := by
          exact List.length_filter_le (fun msg => decide (prio ≤ msg.prio)) mq.queue
        apply le_trans (b:=mq.queue.length)
        · exact H
        · exact Hinv₁
      constructor
      · intros msg Hmsg Hprio
        exact Hinv₂ msg Hmsg
      constructor
      · intros msg₁ Hmsg₁ Hmsg₁'  msg₂ Hmsg₂ Hmsg₂'
        exact Hinv₃ msg₁ Hmsg₁ msg₂ Hmsg₂
      constructor
      · intros msg Hmsg Hmsg'
        exact Hinv₄ msg Hmsg
      constructor
      · exact List.Nodup.filter (fun msg => decide (prio ≤ msg.prio)) Hinv₅
      · have Hsort := List.Pairwise.filter (l := List.map Message.sig mq.queue) (R:=(fun x1 x2 => x2 ≤ x1))
          (fun sig : MessageSig => decide (prio ≤ sig.1)) Hinv₆
        have Heq : List.map Message.sig (List.filter (fun msg => decide (prio ≤ msg.prio)) mq.queue)
                   = List.filter (fun sig => decide (prio ≤ sig.1)) (List.map Message.sig mq.queue) := by
          exact
            List_filter_map mq.queue Message.sig (fun msg => decide (prio ≤ msg.prio))
              (fun sig => decide (prio ≤ sig.1)) (congrFun rfl)
        simp only [Heq, Hsort]

    strengthening mq clk := by
      simp only [Machine.invariant, ge_iff_le, sigs, gt_iff_lt, Refinement.refine,
        OrdinaryRNDEvent.toOrdinaryNDEvent, MQ2.Discard, newFRNDEvent, newRNDEvent, MQ2.messages,
        ne_eq, List_Submset, FRNDEventSpec.toRNDEventSpec, NDEventSpec.to_NDEvent, ↓existsAndEq,
        Multiset.coe_le, List.mem_toFinset, and_true, List.toFinset_eq_empty_iff, and_imp,
        forall_exists_index]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hinv₆ Hgrd₁ msg Hmsg₁ Hmsg₂ am Ham₁ Ham₂
      have Hlen : mq.queue.length = am.queue.length := by
        exact List.Perm.length_eq Ham₁
      have H: 0 < am.queue.length := by
        simp only [← Hlen, Hgrd₁]
      exact List.ne_nil_of_length_pos H

    simulation mq  := fun prio => by
      simp only [Machine.invariant, ge_iff_le, sigs, gt_iff_lt, Refinement.refine,
        OrdinaryRNDEvent.toOrdinaryNDEvent, MQ2.Discard, newFRNDEvent, newRNDEvent, MQ2.messages,
        ne_eq, List_Submset, FRNDEventSpec.toRNDEventSpec, NDEventSpec.to_NDEvent, ↓existsAndEq,
        Multiset.coe_le, List.mem_toFinset, and_true, List.toFinset_filter, decide_eq_true_eq,
        Finset.filter_eq_empty_iff, not_lt, not_forall, not_le, Finset.mem_filter, and_imp,
        forall_exists_index]
      intros Hinv₁ Hinv₂ Hinv₃ Hinv₄ Hinv₅ Hinv₆ Hgrd₁ msg Hmsg₁ Hmsg₂ am Ham₁ Ham₂
      exists { clock := mq.clock
               queue := mq.queue.filter (fun msg => msg.prio ≥ prio) }
      simp only [Ham₂, exists_prop, ge_iff_le, List.toFinset_filter, decide_eq_true_eq,
        List.mem_filter, and_imp, true_and, List.Perm.refl, and_self, and_true]
      let lms := am.queue.filter (fun x => x.prio < prio)
      constructor
      · refine Finset.subset_iff.mpr ?_
        intros msg' Hmsg'
        refine List.mem_toFinset.mpr ?_
        have Hmsg'' : msg' ∈ lms := by
          have h := List.mem_dedup.mpr Hmsg'
          simp only [List.mem_dedup, List.mem_filter, decide_eq_true_eq] at h
          refine List.mem_filter.mpr ?_
          constructor
          · refine List_Perm_in mq.queue am.queue ?_ msg' ?_
            · exact Ham₁
            · exact h.1
          · simp[h.2]
        exact List.mem_of_mem_filter Hmsg''
      · constructor
        · exists msg
        · constructor
          · refine Finset.ext_iff.mpr ?_
            intro msg'
            constructor
            · intro Hmsg'₁
              have h := List_Perm_in mq.queue am.queue Ham₁ msg'
              refine Finset.mem_sdiff.mpr ?_
              simp only [Finset.mem_filter, List.mem_toFinset] at Hmsg'₁
              have ⟨Hmsg'_in,Hmsg'_prio⟩ := Hmsg'₁
              constructor
              · refine List.mem_toFinset.mpr ?_
                apply h
                exact Hmsg'_in
              · intro hf
                simp only [Finset.mem_filter, List.mem_toFinset] at hf
                have ⟨l,r⟩ := hf
                have hyp := Preorder.lt_iff_le_not_ge (α := Prio) msg'.prio prio
                have hyp' := hyp.mp r
                exact hyp'.2 Hmsg'_prio

            · simp
              intro Hmsg'₁ Hmsg'₂
              have Hmsg'_mq : msg'∈ mq.queue :=
              by
                exact List_Perm_in am.queue mq.queue (List.Perm.symm Ham₁) msg' Hmsg'₁
              exact And.intro Hmsg'_mq (Hmsg'₂ Hmsg'_mq )
          · constructor
            · have Hsubp : mq.queue.Subperm am.queue := by exact List.Perm.subperm Ham₁
              have Hsubf := List.Subperm.filter (fun x => decide (prio ≤ x.prio)) Hsubp
              apply List.Subperm.trans (l₂:=(List.filter (fun x => decide (prio ≤ x.prio)) am.queue))
              · exact Hsubf
              · apply List.Sublist.subperm
                · exact List.filter_sublist

            · intros msg₁ Hmsg₁ Hmsg₁' msg₂ Hmsg₂ Hmsg₂'
              have H₁: msg₁.prio ≤ prio := by
                  exact le_of_lt Hmsg₁'
              exact Preorder.le_trans msg₁.prio prio msg₂.prio H₁ Hmsg₂'


  }

end MQueue
