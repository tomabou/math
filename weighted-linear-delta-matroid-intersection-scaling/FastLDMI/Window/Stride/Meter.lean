import FastLDMI.Window.Spool.Strip

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Stride
open MM Queue Session Arms.Dag Foil Spool
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m g : V → V} {q : V → ℤ}
  {l : ℤ} {f : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N' L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e N : ℕ}
  {d : MM.Bank} {ε α : ℝ} {c u : Bool} {R T : V → Prop}
  {a p : Slot V K} {s s' : Live V K}
theorem geometry (u : Peel P Y (· ∈ C) h l f x z) :
    Crown.Branch univ C x.m z.m := by
  obtain ⟨_,_,r,-⟩ := u.valid
  obtain ⟨i,a,d⟩ := r.split
  refine ⟨subset_univ _,?_,?_,fun _ _ p => (u.names _ p).symm,?_,?_,fun _ _ => u.fixed _,
    ⟨i,a,h,u.left,d⟩⟩
  · intro j p k _
    rw [u.root p]; exact (u.label _).symm
  · intro j p k _ n
    exact (u.closed n).mpr p
  · intro j p; rw [u.root p]; exact u.left
  intro j p; exact (u.closed (u.fixed j)).mpr p

def extra (n b c j : ℕ) := 5000*(b+1)*(n+1+c*j)

def reserve (n b : ℕ) (m : V → V) :=
  5000*(b+1)*((n+1)*Crown.spare univ m + Crown.area univ m)

theorem credit (u : Peel P Y (· ∈ C) h l f x z) (t : Crown.Major C z.m H) (n b : ℕ) :
    reserve n b z.m + extra n b C.card (C \ H).card ≤ reserve n b x.m := by
  unfold reserve extra
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have w := geometry u
  have p := Nat.mul_le_mul_left (n+1) w.spare
  rw [Nat.mul_add,Nat.mul_one] at p
  have := w.area t
  omega

theorem reserve_le (v : Axis V) (b : ℕ) (m : V → V) :
    reserve v.len b m ≤ 10000*(v.len+1)^2*(b+1) := by
  have p : Crown.spare univ m ≤ v.len+1 := by
    rw [v.length_eq]; simpa using (Crown.spare_bound univ m).trans (Nat.le_succ _)
  have q := Crown.area_bound univ m
  rw [card_univ,← v.length_eq] at q
  unfold reserve
  apply le_trans (b:=5000*(b+1)*((v.len+1)*(v.len+1)+(v.len+1)^2))
  · gcongr; exact q.trans (by gcongr; omega)
  exact le_of_eq (by ring)

theorem fitting (u : Peel P Y (· ∈ C) h l f x z)
    (a : ∀ i ∈ C, R i) (q : ∀ i, T i → R i ∧ i ∉ C) :
    Pass false x.m z.m R T (Foil.slot false C h f) :=
  ⟨rfl,Row.legal ⟨u.left,u.ready.unit,u.support⟩ _,
    fun _ a _ b => (u.root a).trans (u.root b).symm,u.closed,u.aligned,a,q⟩

theorem raising (u : Join C k f w X) (p : f k = 1) (l : ℤ)
    (a : ∀ i ∈ C, R i) (q : ∀ i, T i → R i ∧ i ∉ C) :
    Pass true w.m (hide w C k l f X).m R T (Foil.slot true C k f) :=
  ⟨rfl,Row.legal ⟨u.member,p,u.supported⟩ _,u.closed,
    fun _ a _ b => ((u.label l _).mp a).trans ((u.label l _).mp b).symm,
    u.merges l,a,q⟩

end Stride

end
end FastLDMI.Gliding
