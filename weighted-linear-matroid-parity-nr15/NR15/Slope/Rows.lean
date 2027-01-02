import NR15.Slope.Offer

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Slope

open NR53 NR53.Wedge NR53.Front NR53.Phys NR53.Repair NR53.Repair.Actual.Middle
open NR15.Run Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H k d t R o i₀ j₀ : ℕ}
  {i j l : Fin n} {p : Mouth.Scale} {a a₀ a₁ : Bank.Old F n} {χ : Fin n → Bool}
  {g g' u : Fin n → Fin n} {S E : Set (Fin n)} {f m : Mem Bool} {w : Mem ℕ}
  {z z₀ : Pencil F} {x : Cabinet F} {A : Grid F}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {v : Actual.Middle.Layer F n} {ι : Type*} {T : ι → ℝ}
  {root : Fin n → Fin n} {V : ℕ → Fin n → F}
  {Y U : Set (Fin n)} {j₁ : ℕ}

def slots (z : Pencil F) (i : ℕ) (w : Mem ℕ) :=
  tab 0 z.dims.1 fun j => if (page z i).1 j then w j+1 else w j

def names (z : Pencil F) (i : ℕ) := Handoff.ids (page z i).1 z.dims.1

def entry (z : Pencil F) (A : Grid F) (i R k j : ℕ) :=
  let c := (fund z i).coeff (side z i) j
  let u := z.pin j
  if k=R then (if j=u then 1 else 0) + c else A j k + c * A u k

def sectionAt (z : Pencil F) (A : Grid F) (i R H : ℕ) (d : Ids) : Grid F :=
  rectangle H d.1 fun k j => entry z A i R k (d.2 j)

def records (z : Pencil F) (A : Grid F) (i R H : ℕ) :=
  let d := names z i
  Handoff.write false d H (sectionAt z A i R H d) A

theorem changed (e : z.dims.1 = n) (l : (page z i₀).1 j.val)
    (w : k < H) (R : ℕ) :
    records z A i₀ R H j.val k = entry z A i₀ R k j.val := by
  have s := Handoff.ids_spec (page z i₀).1 z.dims.1
  obtain ⟨t,y,u⟩ := s.all j.val (by rw [e];exact j.isLt) l
  have c : records z A i₀ R H ((names z i₀).2 t) k =
      sectionAt z A i₀ R H (names z i₀) k t := Handoff.active (s:=false) s w y
  change (names z i₀).2 t = j.val at u
  rw [← u,c]
  exact rectangle_in _ w y

theorem same (l : (page z i₀).1 j₀ ≠ true) (R H k : ℕ) :
    records z A i₀ R H j₀ k = A j₀ k :=
  Handoff.passive (s:=false) (u:=H) (i₀:=k) (A:=sectionAt z A i₀ R H (names z i₀)) (V:=A)
    (Handoff.ids_spec _ z.dims.1) l

theorem limit (e : z.dims.1 = n) (s : Handoff.Marked S (page z i₀).1) :
    (names z i₀).1 = #S.toFinset := by
  unfold names
  rw [e,Handoff.select s le_rfl]
  exact congrArg card (filter_true_of_mem fun i _ => i.isLt)

end NR15.Slope
