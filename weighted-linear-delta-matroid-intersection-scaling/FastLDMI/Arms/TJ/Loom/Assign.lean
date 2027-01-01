import FastLDMI.Arms.TJ.Loom.Mask

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

variable {N N' : List (Block V K)} {Z : Block V K}

theorem Part.row (z : Part h B s D m c W G o) (a : W.Active h B)
    (y : Fin b → K) (q : K) (u : ∀ i, o.omitColumn i.val = true → y i = 0) :
    ∃ r, blank (erased D m W.zone) r ∧ r W.pivot = q ∧ ∀ i, r ⬝ᵥ G.arm i = y i := by
  obtain ⟨r,x,g⟩ := realizes (audit_of_hidden z.hidden) z.hidden.vanish y u
  refine ⟨r + (q-r W.pivot) • W.normal,?_,?_,?_⟩
  · intro i t
    simp [x i t,z.zero i t]
  · simp [a.one]
  intro i
  rw [add_dotProduct,smul_dotProduct,(z.rule.inside i).2,g]
  simp

theorem Part.assign (z : Part h B s D m c W G o) (a : W.Active h B)
    (y : Fin b → K) (q : K)
    (u : ∀ i, (live d s D m W.zone o i.val).result = false → y i = 0)
    (v : W.pivot ∈ erased D m s → q = 0) :
    ∃ r, blank (W.zone ∩ erased D m s) r ∧ r W.pivot = q ∧
      ∀ i, r ⬝ᵥ G.arm i = y i := by
  obtain ⟨r,x,g,h⟩ := z.row a y q (fun i b => u i (live_eq.mpr (.inl b)))
  refine ⟨r,?_,g,h⟩
  intro i k
  obtain ⟨w,b⟩ := mem_inter.mp k
  by_cases t : i = W.pivot
  · subst i; exact g.trans (v b)
  have j := (mem_filter.mp b).2.1
  by_cases c : m i ∈ W.zone
  · exact x i (mem_filter.mpr ⟨w,j,c⟩)
  have n : W.normal i = 0 := by
    by_contra y
    exact t (z.forced i w j y).symm
  obtain ⟨p,l,e,m⟩ := z.isolated i ⟨w,j,c,n⟩
  rw [← Star.dot_unit i r,← e,h]
  exact u p (live_eq.mpr (.inr ⟨i,w,b,c,fun f => t (f.trans z.pivot),l⟩))

variable {pos : Fin b → Fin n} {ρ : Fin n → K}

theorem Part.fit (z : Part h B s D m c X.site G o) (a : X.site.Active h B)
    (j : Positions l X pos) (p : Place G v tgt X pos)
    (u : ∀ i, (live d s D m X.site.zone o i.val).result = false → ρ (pos i) = 0)
    (g : X.site.pivot ∈ erased D m s → ρ X.cap = 0) :
    ∃ r, blank (X.site.zone ∩ erased D m s) r ∧ ∀ i ∈ X.full, r ⬝ᵥ v i = ρ i := by
  obtain ⟨r,x,y,h⟩ := z.assign a (fun i => ρ (pos i)) (ρ X.cap) u g
  refine ⟨r,x,?_⟩
  intro i k
  rcases mem_insert.mp k with rfl|w
  · rw [p.base,Site.base,Star.dot_unit,y]
  obtain ⟨i,rfl⟩ := (j.hit _).mp w
  rw [p.vec,h]

end Loom

end
end FastLDMI.Arms.TJ
