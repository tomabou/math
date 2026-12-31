import Rank2.Forest.Link

/-!
# Scalar tests of a single link
The data frozen at the left endpoint consist of input entries and
oriented determinants. A right endpoint is different precisely when
one of seventeen explicit polynomials is nonzero.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Internal Circuit Duo

abbrev Value (m : ℕ) := Line m ⊕ Fin m × Fin m
abbrev Place := Bool × Fin 2
abbrev Which := Option (Place × Place)

variable {m : ℕ} {K J T U : Type} [Field K] {e : Link m} {c : J}
    {P : Palette m J T K} {Q : Palette m J U K} {C D : Mid m K} {b d : Right m K}
    {p q : Line m} {u : Which}

def place (e : Link m) (x : Place) : Line m :=
  (if x.1 then e.i else e.j,x.2)

theorem on_link (e : Link m) (x : Place) : e.sites (place e x).1 = true := by
  rcases x with ⟨i,j⟩
  cases i
  · exact e.right
  · exact e.left

theorem placed (hp : e.sites p.1 = true) : ∃ x, place e x = p := by
  obtain ⟨i,a⟩ := p
  change e.sites i = true at hp
  rcases pair_cases hp with rfl|rfl
  · exact ⟨(true,a),rfl⟩
  · exact ⟨(false,a),rfl⟩

theorem coherent_iff (hb : Live e.sites b) :
    Coherent e.sites b d ↔ ∀ x y, minor2 b d (place e x) (place e y) = 0 := by
  constructor
  · rintro ⟨k,hk⟩ x y
    have he (z) : d (place e z) () = k * b (place e z) () :=
      congrArg (fun a : Vec K => a (place e z).2 ()) (hk _ (on_link e z))
    rw [minor2,he,he]
    ring
  · intro hf
    let p : Line m := (e.i,pivotIndex b e.i)
    have hp : b p () ≠ 0 := pivot_ne (hb _ e.left)
    obtain ⟨x,hx⟩ := placed (e := e) (p := p) e.left
    refine ⟨d p () / b p (),fun i hi => ?_⟩
    ext j ⟨⟩
    obtain ⟨y,hy⟩ := placed (e := e) (p := (i,j)) hi
    have hm := hf x y
    rw [hx,hy] at hm
    rw [Matrix.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hp,mul_comm]
    exact sub_eq_zero.mp hm

def ratioDiff (e : Link m) (C D : Mid m K) (b d : Right m K) :=
  orient C b e.j e.i * orient D d e.i e.j -
    orient D d e.j e.i * orient C b e.i e.j

theorem ratios_iff (h : Safe e C b) (h' : Safe e D d) :
    (∀ i, e.sites i = true → i ≠ e.tree.root →
      e.tree.ratio D d i = e.tree.ratio C b i) ↔ ratioDiff e C D b d = 0 := by
  by_cases hn : e.i = e.j
  · refine ⟨fun _ => ?_,?_⟩
    · rw [ratioDiff,hn,mul_comm,sub_self]
    · intro _ i hi hne
      change i ≠ e.j at hne
      exact (hne (((pair_cases hi).resolve_right hne).trans hn)).elim
  have hc : orient C b e.i e.j ≠ 0 := (h.orient e.i e.left hn).2
  have hd : orient D d e.i e.j ≠ 0 := (h'.orient e.i e.left hn).2
  have he : e.tree.ratio D d e.i = e.tree.ratio C b e.i ↔ ratioDiff e C D b d = 0 := by
    simp only [Tree.ratio,Link.tree,div_eq_div_iff hd hc,neg_mul,neg_inj,ratioDiff,
      sub_eq_zero]
    exact eq_comm
  exact ⟨fun h => he.mp (h e.i e.left hn),fun h i hi hn => by
    have hq := (pair_cases hi).resolve_right hn
    subst i
    exact he.mpr h⟩

def freeze (c : J) (P : Palette m J T K) : Value m → K
  | .inl p => P.R p c
  | .inr (i,j) => orient P.C (probe P c) i j

def against (c : J) (P : Palette m J T K) (Q : Palette m J U K) : Palette m J (Value m) K :=
  ⟨Q.C,Q.R,freeze c P⟩

def compare (c : J) (e : Link m) : Which → Circuit.Sum (Key m J (Value m))
  | none => Sum.var (.frozen (.inr (e.j,e.i))) * edge c e.i e.j -
      edge c e.j e.i * Sum.var (.frozen (.inr (e.i,e.j)))
  | some (x,y) => Sum.var (.frozen (.inl (place e x))) * entry (place e y) c -
      entry (place e x) c * Sum.var (.frozen (.inl (place e y)))

theorem compare_none :
    (compare c e none).value (against c P Q).read =
      ratioDiff e P.C Q.C (probe P c) (probe Q c) := by
  rw [compare,Sum.value_sub,Sum.value_mul,Sum.value_mul,Sum.value_var,Sum.value_var,
    edge_value,edge_value]
  rfl

theorem compare_some (x y : Place) :
    (compare c e (some (x,y))).value (against c P Q).read =
      minor2 (probe P c) (probe Q c) (place e x) (place e y) := by
  rw [compare,Sum.value_sub,Sum.value_mul,Sum.value_mul,Sum.value_var,Sum.value_var,
    entry_value,entry_value]
  rfl

theorem compare_weight (c : J) (e : Link m) (u) : (compare c e u).weight ≤ 648 := by
  rcases u with _|⟨x,y⟩
  · rw [compare,Sum.weight_sub]
    refine (Nat.add_le_add (Sum.weight_mul ..) (Sum.weight_mul ..)).trans ?_
    simp only [Sum.weight_var]
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ edge_weight)
      (Nat.mul_le_mul_right _ edge_weight)).trans le_rfl
  · rw [compare,Sum.weight_sub]
    exact (Nat.add_le_add (Sum.weight_mul ..) (Sum.weight_mul ..)).trans (by
      simp only [Sum.weight_var,entry_weight]; decide)

def Distinct (c : J) (e : Link m) (P : Palette m J T K) (Q : Palette m J U K) :=
  ¬ Similar e.tree P.C Q.C (probe P c) (probe Q c)

theorem compare_iff (h : Safe e P.C (probe P c)) (h' : Safe e Q.C (probe Q c)) :
    Distinct c e P Q ↔ ∃ u, (compare c e u).value (against c P Q).read ≠ 0 := by
  constructor
  · intro hd
    by_contra! hf
    exact hd ⟨(coherent_iff h.live).mpr (fun x y => by
      simpa only [compare_some] using hf (some (x,y))),
      (ratios_iff h h').mpr (by simpa only [compare_none] using hf none)⟩
  · rintro ⟨(_|⟨x,y⟩),hu⟩ hs
    · rw [compare_none] at hu
      exact hu ((ratios_iff h h').mp hs.ratios)
    · rw [compare_some] at hu
      exact hu ((coherent_iff h.live).mp hs.along x y)

end Rank2.Forest.Secant
