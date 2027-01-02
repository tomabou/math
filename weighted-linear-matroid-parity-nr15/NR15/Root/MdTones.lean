import NR15.Root.MdFileDues
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}



open NR15.Root.Weave NR53.Phys NR53.Repair.Actual
variable {s₁ s₀ s' : Fin n → Bool} {g₁ : V} {o : ℕ}


structure Shares (B : Base V n) (D : V → Act F n) (Δ : Finset (Fin n)) : Prop where
  share : ∀ g, ∃ Z : List (Fin n), Z.Nodup ∧ Exactly Δ (B.area g) Z ∧
    weight B.side Z = gap (B.axis g) (D g).pin B.side

theorem Saved.located (e : Saved B θ π₀ Γ U O)
    (v : Every (offers B D Γ U O) (↑S₀) Δ y) :
    ∀ i ∈ Δ, ∃ g ∈ S₀, i ∈ B.area g := by
  suffices ∀ (T : Set V) (Δ : Finset (Fin n)) y, Every (offers B D Γ U O) T Δ y →
      ∀ i ∈ Δ, ∃ g ∈ T, i ∈ B.area g from this _ _ _ v
  intro T Δ y ev
  induction ev with
  | empty => simp
  | @more S i J J' x y z m q co t ih =>
    intro k h
    rcases mem_union.mp h with a|a
    · obtain ⟨Z,w⟩ := q.2
      exact ⟨i,m,e.zone i ▸ (w.inside k ((w.labels _).mpr ⟨k,a,rfl⟩))⟩
    obtain ⟨g,b,r⟩ := ih _ a
    exact ⟨g,b.1,r⟩

set_option maxHeartbeats 1200000 in
theorem Saved.shares (e : Saved B θ π₀ Γ U O) (d : Lineage B D)
    (v : Every (offers B D Γ U O) Set.univ Δ y) (q : y ≠ 0) : Shares B D Δ := by
  constructor
  intro g
  let S := univ.erase g
  have sn : Set.univ = {g} ∪ (↑S : Set V) := by ext i;by_cases a : i=g <;> simp [a,S]
  obtain ⟨J,J',z,w,x,t,rfl,rfl⟩ := v.split sn (by simp [S])
  have nz : z ≠ 0 := fun h => q (by rw [h,zero_mul])
  obtain ⟨r,Q,A₀,Z,v,w₀,b,leg,a,off,eq,rel,f₀⟩ := e.child g
  have held := (d g).proper.held
  rw [← e.zone] at held
  obtain ⟨u,h⟩ := x.single (j:=g) rfl
  rw [rel] at f₀
  obtain ⟨f,h⟩ := h
  rw [rel] at f
  rw [eq] at h
  have m := tracked held e.odd (show (0:ℤ) < 1 by omega) b leg a off f₀ f (fun _ => h)
  obtain ⟨_,Z₀,_,_,_,_,_,_,_,p⟩ := m.recover nz
  obtain ⟨X,r⟩ := m.source nz
  have y₁ := p.identifies r
  refine ⟨Z₀,p.link.nodup,?_,p.balance⟩
  intro i
  rw [y₁]
  simp only [footprint,Set.mem_ofPred_eq,Finset.mem_coe,mem_union]
  constructor
  · rintro ⟨_,b,rfl⟩
    exact ⟨(e.zone g) ▸ (r.inside _ ((r.labels _).mpr ⟨_,b,rfl⟩)),.inl b⟩
  rintro ⟨s,b|b⟩
  · exact ⟨_,b,rfl⟩
  obtain ⟨j,t',s'⟩ := e.located t i b
  exact (Set.disjoint_left.mp (B.apart j g (mem_erase.mp t').1) s' s).elim

variable (m₀ : Shares B D Δ)
include m₀

theorem Shares.count (j : V) (s : signs s₀ = B.side)
    (t : ∀ i ∈ B.area j, signs s' i = onSide (↑Δ) B.side i) :
    dark s' (B.area j) = dark s₀ (B.area j) - gap (B.axis j) (D j).pin B.side := by
  obtain ⟨Z,w,y,a⟩ := m₀.share j
  have z := dark_change (χ:=s₀) (χ':=s') w y (by rw [s];exact t)
  rw [s,a] at z
  exact z

omit m₀ in
theorem edge_count (s : signs s₀ = B.side) (j : V) (p : (D j).pin ∈ B.area j)
    (t : ∀ i ∈ B.area j, signs s₁ i = edge (B.axis j) (D j).pin B.side i) :
    dark s₁ (B.area j) = dark s₀ (B.area j) - gap (B.axis j) (D j).pin B.side := by
  by_cases a : B.axis j = (D j).pin
  · rw [a, gap_self,sub_zero]
    apply sum_congr rfl
    intro i _
    by_cases q : i ∈ B.area j
    · have e := t _ q
      rw [a,edge_self,← s] at e
      unfold signs at e
      cases h : s₁ i <;> cases w : s₀ i <;> simp [q,h,w] at e ⊢
    simp [q]
  let Z := [B.axis j,(D j).pin]
  have t₀ : Exactly {i | i ∈ Z} (B.area j) Z := by
    intro i;constructor
    · intro y
      refine ⟨?_,y⟩
      simp only [Z,List.mem_cons,List.not_mem_nil,or_false] at y
      rcases y with rfl|rfl
      · exact B.mem _
      exact p
    exact fun w => w.2
  have z : Z.Nodup := by simp [Z,a]
  have x := dark_change (χ:=s₀) (χ':=s₁) z t₀ (by
    intro i c
    rw [t i c,s]
    by_cases w : i = B.axis j
    · subst i;simp [edge,switch,onSide,Z,a]
    by_cases w' : i = (D j).pin
    · subst i;simp [edge,switch,onSide,Z,Ne.symm a]
    simp [edge,switch,onSide,Z,w,w'])
  rw [s] at x
  simpa [gap,switch,Ne.symm a,Z,weight] using x

theorem Shares.agree (s : signs s₀ = B.side) (j : V) (p : (D j).pin ∈ B.area j)
    (t : ∀ i ∈ B.area j, signs s₁ i = edge (B.axis j) (D j).pin B.side i)
    (f : ∀ i ∈ B.area j, signs s' i = onSide (↑Δ) B.side i) :
    dark s' (B.area j) = dark s₁ (B.area j) :=
  (m₀.count j s f).trans (edge_count s j p t).symm

omit m₀ in
theorem sets_agree (L : Set (Fin n))
    (off : ∀ i ∈ L, (∀ g, i ∉ B.area g) → signs s' i = signs s₁ i)
    (atCut : ∀ g, dark s' (B.area g) = dark s₁ (B.area g))
    (whole : ∀ g, ∀ i ∈ B.area g, i ∈ L → B.area g ⊆ L) :
    dark s' L = dark s₁ L := by
  let score (i : Fin n) := if i ∈ L then (if s' i then (1:ℤ) else 0) -
    (if s₁ i then 1 else 0) else 0
  have v : dark s' L - dark s₁ L = ∑ i, score i := by
    rw [dark,dark,← sum_sub_distrib]
    apply sum_congr rfl;intro i _
    by_cases h : i ∈ L <;> simp [h,score]
  let P (i : Fin n) (j : V) := if i ∈ B.area j then score i else 0
  have w (i : Fin n) : score i = ∑ j, P i j := by
    by_cases a : ∃ g, i ∈ B.area g
    · obtain ⟨j,t⟩ := a
      rw [Finset.sum_eq_single j]
      · simp [P,t]
      · intro l _ h;simp [P,Set.disjoint_left.mp (B.apart j l (Ne.symm h)) t]
      simp
    push Not at a
    simp [P,a]
    by_cases y : i ∈ L
    · have f := off i y a
      unfold signs at f
      cases d : s' i <;> cases e : s₁ i <;> simp [score,d,e,y] at f ⊢
    simp [score,y]
  apply sub_eq_zero.mp
  rw [v]
  simp_rw [w]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  by_cases d : ∃ i ∈ B.area j, i ∈ L
  · obtain ⟨i,c,l⟩ := d
    have e := whole j i c l
    rw [← sub_eq_zero.mpr (atCut j),dark,dark,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases y : i ∈ B.area j
    · simp [P,y,e y,score]
    simp [P,y]
  push Not at d
  apply sum_eq_zero
  intro i _
  by_cases h : i ∈ B.area j
  · simp [P,score,h,d i h]
  simp [P,h]

end NR53.Wedge.Spin.Deferred.Nested
