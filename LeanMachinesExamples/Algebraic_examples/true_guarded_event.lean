import LeanMachines.Event.Basic
import LeanMachines.Event.Ordinary
import LeanMachines.Event.Convergent
import LeanMachines.NonDet.Ordinary
import LeanMachines.Event.Algebra.Ordinary




def Event_true_guard [Machine CTX M] (ev : OrdinaryEvent M α β)
  (hdec : ∀ m : M, ∀ x : α, Decidable (ev.guard m x)) :
  OrdinaryEvent M α (β ⊕ α) :=

  {
    action m x _ :=
      if h : ev.guard m x then
        let (y,m') := ev.action m x h ; (.inl y,m')
      else (.inr x, m)
    po     := {
      safety := by
        intros m x hinv hgrd
        simp only
        split
        case isTrue ht =>   exact ev.po.safety m x hinv ht
        case isFalse hf =>  exact hinv
    }
  }
