import GeneralMatching.Transport.Optimal

/-! 辞書式順序。二段階最適化と相補性を同じ整数フローに対して述べる。 -/
namespace GM.FlowLP
open Finset
noncomputable section
variable {ι V : Type} {a b : ι → V} {E F : Finset ι} {d : (V → ℝ) → ℝ}
  {c w : ι → ℝ} {x y : ι → ℕ} {p q : V → ℝ}

structure LexOpt (a b : ι → V) (E : Finset ι) (d : (V → ℝ) → ℝ)
    (c w : ι → ℝ) (x : ι → ℕ) : Prop extends Optimal a b E d c x where
  second : ∀ y, Optimal a b E d c y → cost E x w ≤ cost E y w

def Tight (a b : ι → V) (E : Finset ι) (c : ι → ℝ) (p : V → ℝ) :=
  E.filter (fun i => grad a b p i = c i)

structure LexDual (a b : ι → V) (E : Finset ι) (c w : ι → ℝ)
    (x : ι → ℕ) (p q : V → ℝ) : Prop where
  first : Dual a b E c x p
  second : Dual a b (Tight a b E c p) w x q

def Supported (E F : Finset ι) (x : ι → ℕ) := ∀ i ∈ E, x i ≠ 0 → i ∈ F

theorem Supported.cost_eq (h : Supported E F x) (sub : F ⊆ E) (c : ι → ℝ) :
    cost F x c = cost E x c := by
  refine sum_subset sub fun i hi hn => ?_
  have eq : x i = 0 := by_contra fun ne => hn (h i hi ne)
  simp [eq]

theorem Supported.restrict (h : Supported E F x) (sub : F ⊆ E) (bal : Balanced a b E d x) :
    Balanced a b F d x := fun z => (h.cost_eq sub _).trans (bal z)

theorem Dual.support (h : Dual a b E c x p) : Supported E (Tight a b E c p) x :=
  fun i hi hn => mem_filter.mpr ⟨hi,h.eq i hi hn⟩

variable [DecidableEq ι]

def pad (F : Finset ι) (x : ι → ℕ) (i : ι) := if i ∈ F then x i else 0

theorem pad_cost (sub : F ⊆ E) (x : ι → ℕ) (c : ι → ℝ) :
    cost E (pad F x) c = cost F x c := by
  have hs : Supported E F (pad F x) := fun i _ hn => by_contra fun no => hn (if_neg no)
  rw [← hs.cost_eq sub]
  exact sum_congr rfl (fun i hi => by simp [pad,hi])

theorem on_face (h : Dual a b E c x p) (bal : Balanced a b (Tight a b E c p) d y) :
    Optimal a b E d c (pad (Tight a b E c p) y) := by
  have both : Dual a b E c (pad (Tight a b E c p) y) p := by
    refine ⟨h.le,fun i hi nz => ?_⟩
    exact (mem_filter.mp (show i ∈ Tight a b E c p by
      exact by_contra fun hn => nz (if_neg hn))).2
  exact both.optimal (fun z => (pad_cost (filter_subset _ _) y _).trans (bal z))

theorem LexOpt.price (h : LexOpt a b E d c w x) : ∃ p q, LexDual a b E c w x p q := by
  obtain ⟨p,hp⟩ := h.toOptimal.price
  have sub : Tight a b E c p ⊆ E := filter_subset _ _
  have opt : Optimal a b (Tight a b E c p) d w x := by
    refine ⟨hp.support.restrict sub h.bal,fun y hy => ?_⟩
    rw [hp.support.cost_eq sub]
    exact (h.second _ (on_face hp hy)).trans_eq (pad_cost sub y _)
  obtain ⟨q,hq⟩ := opt.price
  exact ⟨p,q,hp,hq⟩

omit [DecidableEq ι] in
theorem LexDual.common (h : LexDual a b E c w x p q) (bal : Balanced a b E d x)
    (opt : LexOpt a b E d c w y) : LexDual a b E c w y p q := by
  have one := h.first.common bal opt.toOptimal
  have sub : Tight a b E c p ⊆ E := filter_subset _ _
  have hb := h.first.support.restrict sub bal
  have hy := one.support.restrict sub opt.bal
  refine ⟨one,h.second.common hb ⟨hy,fun z hz => ?_⟩⟩
  have bound := opt.second x (h.first.optimal bal)
  rw [← one.support.cost_eq sub,← h.first.support.cost_eq sub] at bound
  exact bound.trans ((h.second.optimal hb).min z hz)

end
end GM.FlowLP
