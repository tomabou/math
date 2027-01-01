import FastLDMI.Numeric.Entry.Initial

/-!
# Initial chart for the sign digit

Add one isolated unit edge per possible later branch. Their prices are
zero, so the first chart uses precisely the same lower bound as the
unpadded input. All real price information comes from the incoming
fees and the common reset mark.
-/

open Finset LDMI Sum

namespace FastLDMI.Numeric.Entry.Sign

open Scaling

variable {T I V K : Type}

def point (T : Type) (v : V) : Tree T V :=
  ⟨{v},∅,fun _ => v,fun _ => v,fun _ => false,fun _ _ => false,fun _ => v,fun _ => 0⟩

theorem shape (T : Type) (v : V) : (point T v).Shape := by
  constructor <;> simp [point]

theorem metric (T : Type) (v x y : V) : (point T v).metric x y = 0 := by
  simp [Tree.metric,point]

abbrev Enlarged (V T : Type) := (V ⊕ V) ⊕ T

def route : Axes (Enlarged V T) I → (V ⊕ V) ⊕ Axes T I
  | inl (inl h) => inl h
  | inl (inr t) => inr (inl t)
  | inr i => inr (inr i)

def assign (l : ℤ) (c : I → ℤ) : Axes (Enlarged V T) I → ℤ
  | inl (inl _) => 0
  | inl (inr _) => 2 * (1 + l)
  | inr (inl i) | inr (inr i) => c i / 2

variable [DecidableEq V] [Field K]

def start (v : V) (A : Mat (Axes T I) K) (l : ℤ) (c : I → ℤ) :
    Initial (Enlarged V T) V I K :=
  ⟨point _ v,fun _ => v,
    fun x y => blocks (unitPair V K) A (route x) (route y),assign l c⟩

variable {A : Mat (Axes T I) K} {l : ℤ} {b : I → ℤ} {v : V}

theorem alt (a : Alt A) (v : V) (l : ℤ) (c : I → ℤ) : Alt (start v A l c).mat := by
  have h := (unitAlt V K).blocks a
  exact ⟨fun _ => h.diag _,fun _ _ => h.skew _ _⟩

omit [DecidableEq V] in
theorem priced (b : I → ℤ) (l : ℤ) (x : Axes (Enlarged V T) I) :
    assign l (marked b (fun _ => l)) x =
      Sum.elim (fun _ => (0 : ℤ)) (First.physical b l) (route x) := by
  rcases x with (_|_)|(_|_) <;> simp [route,assign,marked,price,First.physical] <;> omega

theorem safe (z : First.isolated A) (sgn : ∀ i, b i = -1 ∨ b i = 0)
    (hl : 0 ≤ l) (v : V) :
    let S := start v A l (marked b (fun _ => l))
    Fits S.tree S.site S.mat S.prices := by
  intro S x y
  change blocks (unitPair V K) A (route x) (route y) ≠ 0 →
    ((point (Enlarged V T) v).metric _ _ : ℤ) ≤
      assign l (marked b (fun _ => l)) x + assign l (marked b (fun _ => l)) y
  rw [metric,priced,priced,Nat.cast_zero]
  cases route x <;> cases route y <;> simp only [blocks,Sum.elim_inl,Sum.elim_inr]
  · intro
    omega
  · exact fun h => False.elim (h rfl)
  · exact fun h => False.elim (h rfl)
  · exact First.safe z sgn hl _ _

omit [DecidableEq V] in
theorem even (b : I → ℤ) (l : ℤ) (x : Axes (Enlarged V T) I) :
    assign l (marked b (fun _ => l)) x % 2 = 0 := by
  rcases x with (_|_)|(_|_) <;> simp only [assign,marked,price] <;> omega

variable [Fintype V] [Fintype I] [Fintype T] [DecidableEq T] [DecidableEq I]

omit [Fintype I] in
theorem route_axes (s : Finset I) :
    (axes (univ : Finset (Enlarged V T)) s).image route =
      (univ : Finset (V ⊕ V)).disjSum (axes univ s) := by
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨((h|t)|(i|i)),h,rfl⟩ <;> simp_all [route]
  · intro hx
    rcases x with h|(t|(i|i))
    · exact ⟨inl (inl h),by simp,rfl⟩
    · exact ⟨inl (inr t),by simp,rfl⟩
    · exact ⟨inr (inl i),by simpa using hx,rfl⟩
    · exact ⟨inr (inr i),by simpa using hx,rfl⟩

theorem family (a : Alt A) (v : V) (l : ℤ) (c : I → ℤ) :
    Complete (start v A l c).mat = Complete A := by
  funext d
  apply propext
  have inj : Function.Injective (route (V:=V) (T:=T) (I:=I)) := by
    rintro ((h|t)|i) ((j|u)|k) e <;> simp_all [route]
  have e : Reg (blocks (unitPair V K) A) ((axes univ d).image route) ↔
      Complete (start v A l c).mat d := reg_image inj (fun _ _ _ _ => rfl)
  have r : Reg (unitPair V K) univ := unitReg univ
  rw [← e,route_axes,reg_sum (unitAlt V K) a,and_iff_right r]
  rfl

omit [Fintype I] [DecidableEq I] [DecidableEq T] in
theorem floor (A : Mat (Axes T I) K) (v : V) (l : ℤ) (c : I → ℤ) :
    (start v A l c).floor = -((Fintype.card T : ℤ) * (2 * (1+l))) := by
  unfold Initial.floor total
  rw [← univ_disjSum_univ,sum_disjSum]
  simp [terminalSum,start,assign,Tree.lengthSum,point]

theorem cert (a : Alt A) (z : First.isolated A) (v : V)
    (sgn : ∀ i, b i = -1 ∨ b i = 0) {n : ℕ} (size : Fintype.card T ≤ n) :
    let l := Driver.reset n
    let c := marked b (fun _ => l)
    (start v A l c).Cert (Complete A) c (Dispatch.Engine.firstFloor n) := by
  intro l c
  have hl : 0 ≤ l := Int.natCast_nonneg _
  refine ⟨family a v l c,alt a v l c,shape _ v,fun _ => mem_singleton_self v,
    by simp [Tree.OddCuts,start,point],?_,safe z sgn hl v,?_,?_⟩
  · intro x _ y _
    let R := point (Enlarged V T) v
    change (assign l c x + assign l c y -
      (R.metric (R.place (fun _ => v) x) (R.place (fun _ => v) y) : ℤ)) % 2 = 0
    unfold R
    rw [metric]
    have ex := even b l x
    have ey := even b l y
    unfold c
    omega
  · funext i
    simp only [pairSum,start,assign,c,marked,price]
    omega
  · rw [floor]
    apply neg_le_neg
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)

end FastLDMI.Numeric.Entry.Sign
