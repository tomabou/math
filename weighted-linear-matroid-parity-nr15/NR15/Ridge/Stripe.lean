import NR15.Ridge.Bound

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ridge

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}

abbrev Layer (n : ℕ) := Fin n × Set (Fin n)
def point (a : Deck F n) (i : Fin n) (d : ℕ) : Layer n := (tip a d i,zone a d i)
def strip (a : Deck F n) (i : Fin n) (d : ℕ) := (List.range d).map (point a i)
def vanished (i : Fin n) (r : Stroke F n) : List (Layer n) :=
  strip r.left i (r.fall i)
def losses (L : List (Stroke F n)) (i : Fin n) := L.flatMap (vanished i)

@[simp] theorem strip_length (a : Deck F n) (i : Fin n) (d : ℕ) :
    (strip a i d).length = d := by simp [strip]

theorem get_strip (g : t < (strip a i d).length) :
    (strip a i d)[t] = point a i t := by simp [strip]

theorem front (g : d ≤ t) : List.IsPrefix (strip a i d) (strip a i t) := by
  rw [List.prefix_iff_eq_take,strip_length]
  rw [strip,strip,← List.map_take,List.take_range,min_eq_left g]

theorem adjust {r : Stroke F n} (g : r.Valid) (w : Trail r.right b L₁) (i : Fin n) :
    strip r.left i (width r.left b (r::L₁) i) =
      (vanished i r ++ strip r.right i (width r.right b L₁ i)).drop (r.rise i) := by
  apply List.ext_getElem
  · rw [List.length_drop,List.length_append,strip_length,strip_length,vanished,strip_length,
      Trail.step g i w,Nat.add_comm (r.fall i)]
  intro j h l
  rw [get_strip,List.getElem_drop]
  rw [strip_length] at h
  have u := h.trans_le ((Trail.cons g w).short i)
  have m : (vanished i r).length = r.fall i := strip_length _ _ _
  by_cases e : r.rise i+j < r.fall i
  · obtain ⟨rfl,e',_⟩ := g.at_top (d:=j) (i:=i) (by omega)
    rw [List.getElem_append_left (by omega)]
    exact ((get_strip (a:=r.left) (i:=i) (d:=r.fall i) (t:=r.rise i + 0) (by rwa [strip_length])).trans (congrArg (point r.left i) (by omega))).symm
  rw [List.getElem_append_right (by omega),get_strip]
  obtain ⟨_,v,c⟩ := g.zone_eq (t:=r.rise i+j-(vanished i r).length) u.le (by omega)
  rw [point,point,v,c]

theorem Trail.charge (g : Trail a b L₁) (i : Fin n) :
    List.Sublist (strip a i (width a b L₁ i)) (losses L₁ i) := by
  induction g with
  | nil => simp [width,low,strip]
  | @cons _ r L w v ih =>
    rw [adjust w v,losses,List.flatMap_cons]
    exact (List.drop_sublist ..).trans (ih.append_left _)


end NR15.Ridge
