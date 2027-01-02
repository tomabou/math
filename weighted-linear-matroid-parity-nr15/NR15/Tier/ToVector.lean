import NR15.Tier.ToPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Desk
open NR53 Front Classical NR15.Petal
variable {F : Type} [Field F] [DecidableEq F] {i j k n t m cap goal : ℕ}
  {z : Agenda F} {s : Series F} {cards : Fin n → Agenda F}
  {pairs : Fin n → Fin n × Fin n}
  {I : Type*} {T : I → ℝ}
set_option maxHeartbeats 800000
open Vault
variable {S : Table F}
set_option maxRecDepth 4000
open Finset Matrix NR53.Skew NR53.Phys.Uncut NR53.Repair
variable {N J : Matrix (Fin n) (Fin n) F} {h l r : Fin n}
  {w : Work F} {x : Fin n → F} {q : Mem F} {A : Grid F} {color : Fin n → Bool}
  {X : Type} {b : X → Work F} {c : X → ℕ}
  {y : X → Mem F}

def combine (z : Agenda F) (s : Solo.State F) (t : ℕ) (u a b h : F) :=
  let f := fun x => Solo.probe (a,b) (branch (front z) x).2
  if active z t then
    (if localPair z then f (peak z) else u) - used (tag z) t * h
  else if localPair z then f s else u

def spot (w : Work F) (k : ℕ) (q : Mem F) :=
  let z := cardsAt w k
  combine z (currentState z (atTime w)) (atTime w) (q k) (q (leftAt w k)) (q (rightAt w k)) (q (rootAt w))

structure Transform (n : ℕ) (N : Matrix (Fin n) (Fin n) F) (w : Work F) : Prop where
  map : ∀ k : Fin n, ∃ i j h : Fin n,
    leftAt w k.val = i.val ∧ rightAt w k.val = j.val ∧ rootAt w = h.val ∧
    N k = newRow h k (cardsAt w k.val) i j (atTime w)

theorem collect_eq (v : Transform n N w) (k : Fin n) :
    spot w k.val q = (N *ᵥ fun j : Fin n => q j.val) k := by
  obtain ⟨i,j,h,a,b,c,e⟩ := v.map k
  change _ = N k ⬝ᵥ _
  rw [e]
  simp only [spot,a,b,c,combine,active_iff,newRow,armRow,mountRow]
  split_ifs <;>
    simp only [ray,sub_dotProduct,add_dotProduct,smul_dotProduct,axis_dot,smul_eq_mul,Solo.probe] <;>
    ring

theorem fixed_combine :
    Fixed F (fun p : ((Agenda F × ℕ) × Solo.State F) × (F × F) × F × F =>
      combine p.1.1.1 p.1.2 p.1.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) := by
  unfold combine used
  simp only [Vault.scheduled_eq]
  wireStep

theorem fixed_spot (g : Fixed F b) (l : Fixed F c)
    (u : Fixed F (fun v => y v (c v)))
    (i : Fixed F (fun v => y v (leftAt (b v) (c v))))
    (j : Fixed F (fun v => y v (rightAt (b v) (c v))))
    (r : Fixed F (fun v => y v (rootAt (b v)))) :
    Fixed F (fun v => spot (b v) (c v) (y v)) := by
  have z : Fixed F (fun x : Work F × ℕ => (cardsAt x.1 x.2,atTime x.1)) := by wireStep
  have a := (g.pair l).seq z
  exact ((a.pair (a.seq fixed_now)).pair ((u.pair i).pair (j.pair r))).seq fixed_combine

end NR15.Chamber.Desk

