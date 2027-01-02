import NR15.Current.Rows
import NR15.Cone.Warm
import NR15.Contact.Fit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Current

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR15.Cedar NR53.Branched.Restitch
variable {f g : Replace.Packet F} {Z : Set (Fin m)} {G : Set (Fin n)}
  {μ : Fin n → Prop} {φ : Fin m → Prop} {b₀ b₁ : ℕ} {θ : Bool}
  {R : Request F} {ν : Reprice.Task (Ordinary.Name p T) m}
variable {ν₀ : Reprice.Task (Ordinary.Name p S) m} {S₀ : Postorder.Split.Table}
set_option quotPrecheck false

open NR15.Cone NR15.Root.High.Logbook NR15.Mouth
variable {P P' : Scale} {k₀ : ℕ} {C : Matrix (Fin n) (Fin n) F}


theorem turns [NeZero n] (b : Archived a α q x θ f) (h : Holds A w L J S a d v l x)
    (c : Masks u K T) (e : Tight A w L J S K T) (k : ℕ) (r₀ : k < f.1) :
    ∃ Z : List (Fin n), Z.Nodup ∧ (∀ i ∈ Z, i ∈ Old.area n f k) ∧
      -2 ≤ Wedge.weight (signs (leafBits n x)) Z ∧
      ∀ i ∈ Old.area n f k, switched (leafBits n x) (a.used (J ∆ K) T).reverse i =
        switched (leafBits n x) Z i := by
  obtain ⟨m,t⟩ := Contact.holds h
  obtain ⟨_,_,_,_,j⟩ := b.prepare h c e m t
  obtain ⟨i,z,p₀⟩ := j.point (o:=k) r₀
  obtain ⟨Z,n₀,g,o⟩ := p₀.side
  have l (j : Fin n) : j ∈ Z ↔ j ∈ Old.area n f k ∧ j ∈ a.order (J ∆ K) :=
    (g j).trans (and_congr_left' (p₀.area _).symm)
  refine ⟨Z,n₀,fun i h => ((l i).mp h).1,?_,?_⟩
  · unfold onSide at o
    unfold signs at o ⊢
    split_ifs at o <;> omega
  have y := Laurel.contains b
  intro i m
  have t : i ∈ α.zone := y.inside k (Nat.zero_le _) r₀ i m
  have a₁ : i ∉ a.cuts T := fun q => j.outside i q t
  simp only [switched,Layout.used,List.mem_reverse,List.mem_append,l,m,true_and,a₁,or_false]


end NR15.Current
