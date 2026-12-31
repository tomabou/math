import Rank2.Stack
import Rank2.Three

/-! A projective three-point grid over every field, including the field
with two elements. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Grid
open Matrix Pencil Compress

abbrev Tag := Fin 3
abbrev Word (m : ℕ) := Fin m → Tag

variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S] {K : Type} [Field K]

def first (R : Type) [CommRing R] (t : Tag) : R := if t = 2 then 0 else 1
def second (R : Type) [CommRing R] (t : Tag) : R := if t = 0 then 0 else 1

def active (c : Word m) : Support m := fun i => decide (c i ≠ 0)

def hom (B : Basic m R) (a b : Fin m → R) : Matrix (Box m) (Box m) R :=
  Matrix.of fun i j => match i,j with
    | .inl _, .inl _ => 0
    | .inr v, .inl w => -B.E v w
    | .inl v, .inr w => B.D v w * b w.1
    | .inr v, .inr w => (if v = w then a w.1 else 0) + B.Z v w * b w.1

def point (B : Basic m R) (c : Word m) : Matrix (Box m) (Box m) R :=
  hom B (fun i => first R (c i)) (fun i => second R (c i))

def changeRing (B : Basic m R) (f : R →+* S) : Basic m S :=
  ⟨B.D.map f,B.E.map f,B.Z.map f⟩

theorem map_hom (B : Basic m R) (f : R →+* S) (a b : Fin m → R) :
    (hom B a b).map f = hom (changeRing B f) (f ∘ a) (f ∘ b) := by
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp [hom, changeRing,apply_ite]

theorem map_point (B : Basic m R) (f : R →+* S) (c : Word m) :
    (point B c).map f = point (changeRing B f) c := by
  unfold point
  rw [map_hom]
  congr 1 <;> funext i
  · by_cases hi : c i = 2 <;> simp [first,hi]
  · by_cases hi : c i = 0 <;> simp [second,hi]

theorem hom_eq (B : Basic m K) (a b : Fin m → K) :
    hom B a b = fromBlocks 0 (B.D * scales b) (-B.E) (scales a + B.Z * scales b) := by
  ext i j
  cases i <;> cases j <;> simp [hom,scales,Matrix.mul_diagonal,Matrix.diagonal_apply]
  split <;> simp_all

theorem ordinary (B : Basic m K) (b : Fin m → K) :
    hom B (fun _ => 1) b = B.value (scales b) := by
  rw [hom_eq]
  simp [scales,Core.value,Matrix.diagonal_one]

def shift (B : Basic m K) (a b : Fin m → K) (i : Fin m) (t : Tag) :=
  hom B (Function.update a i (first K t)) (Function.update b i (second K t))

def pairCols (i : Fin m) : Finset (Box m) := {.inr (i,0),.inr (i,1)}

theorem mem_pairCols (i : Fin m) (q : Line m) :
    (Sum.inr q : Box m) ∈ pairCols i ↔ q.1 = i := by
  rcases q with ⟨k,t⟩
  simp [pairCols]
  by_cases h : k = i
  · have : t = 0 ∨ t = 1 := by omega
    simp [h,this]
  · simp [h]

theorem two (B : Basic m K) (a b : Fin m → K) (i : Fin m) (ha : a i = 1) :
    Three.Changes (pairCols i) (b i) (hom B a b)
      (shift B a b i 0) (shift B a b i 1) (shift B a b i 2) := by
  refine ⟨Finset.card_le_two,?_,?_⟩
  · rintro (j|j) (q|q) h
    · simp [pairCols] at h
    · have he := (mem_pairCols i q).mp h
      simp [hom,shift,he,first,second]
      ring
    · simp [pairCols] at h
    · have he := (mem_pairCols i q).mp h
      simp [hom,shift,he,ha,first,second]
      ring
  · rintro (j|j) (q|q) h
    · simp [shift,hom]
    · have he := mt (mem_pairCols i q).mpr h
      simp [hom,shift,he]
    · simp [shift,hom]
    · have he := mt (mem_pairCols i q).mpr h
      simp [hom,shift,he]

theorem step (B : Basic m K) (a b : Fin m → K) (i : Fin m) (ha : a i = 1) :
    ∃ t : Tag, (hom B a b).rank ≤ (shift B a b i t).rank := by
  rcases Three.three_ranks (two B a b i ha) with h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩


def patch (s : Finset (Fin m)) (c : Word m) (h : Tag → K) (a : Fin m → K) : Fin m → K :=
  fun i => if i ∈ s then h (c i) else a i

omit [Field K] in
theorem patch_insert {s : Finset (Fin m)} {i : Fin m} (hi : i ∉ s) (c : Word m)
    (t : Tag) (h : Tag → K) (a : Fin m → K) :
    patch (insert i s) (Function.update c i t) h a =
      patch s c h (Function.update a i (h t)) := by
  funext j
  by_cases hj : j = i
  · simp [hj,patch,hi]
  · simp [patch,hj]

theorem partial_hit (B : Basic m K) (s : Finset (Fin m)) (a b : Fin m → K)
    (ha : ∀ i ∈ s, a i = 1) :
    ∃ c : Word m, (hom B a b).rank ≤
      (hom B (patch s c (first K) a) (patch s c (second K) b)).rank := by
  induction s using Finset.induction_on generalizing a b with
  | empty => exact ⟨fun _ => 0,by
      have he : ∀ (h : Tag → K) (v : Fin m → K), patch ∅ (fun _ => 0) h v = v := by
        intro h v; funext i; simp [patch]
      rw [he,he]⟩
  | @insert i s hi ih =>
    obtain ⟨t,ht⟩ := step B a b i (ha i (Finset.mem_insert_self _ _))
    have h₁ : ∀ j ∈ s, Function.update a i (first K t) j = 1 := by
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      rw [Function.update_of_ne hji]
      exact ha j (Finset.mem_insert_of_mem hj)
    obtain ⟨c,hc⟩ := ih _ (Function.update b i (second K t)) h₁
    refine ⟨Function.update c i t,?_⟩
    rw [patch_insert hi,patch_insert hi]
    exact ht.trans hc

theorem hit (B : Basic m K) (s : Support m) (x : Fin m → K) :
    ∃ c : Word m, active c ≤ s ∧ (B.value (scales (masked s x))).rank ≤ (point B c).rank := by
  let S := Finset.univ.filter fun i => s i = true
  obtain ⟨c,hc⟩ := partial_hit B S (fun _ => 1) (masked s x) (fun _ _ => rfl)
  let d : Word m := fun i => if s i then c i else 0
  have h₁ : patch S c (first K) (fun _ => 1) = fun i => first K (d i) := by
    funext i
    cases he : s i <;> simp [S,patch,d,he,first]
  have h₂ : patch S c (second K) (masked s x) = fun i => second K (d i) := by
    funext i
    cases he : s i <;> simp [S,patch,d,he,second,masked]
  rw [ordinary,h₁,h₂] at hc
  refine ⟨d,?_,hc⟩
  intro i
  cases he : s i <;> simp [active,d,he]

end Rank2.Grid
