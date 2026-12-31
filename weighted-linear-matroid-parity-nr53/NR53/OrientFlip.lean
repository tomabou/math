import NR53.RestartTransition

/-! The row bit on the first leg equals membership of the original pair. Both bits flip, including in characteristic two. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}

variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}

def Oriented (J : Selection p) (v : Addr) (x : Tableau F) : Prop :=
  ∀ i : Fin p, x.1.2.1 (v.1 i.val) = true ↔ i ∈ J

theorem used_iff (a : Layout p S n) (V : Selection p) (T : Selection r)
    (j : Fin p) (u : Bool) : a.leg (j,u) ∈ a.used V T ↔ j ∈ V := by
  rw [Layout.used,List.mem_append,a.real,a.single]
  refine ⟨?_,fun h => Or.inl ⟨j,h,u,rfl⟩⟩
  rintro (⟨k,e,b,g⟩|⟨k,_,g⟩)
  · have h : j = k := congrArg Prod.fst (a.pair g)
    exact h.symm ▸ e
  · exact (a.apart _ _ g.symm).elim

theorem Oriented.exchange (h : Oriented J v x) (b : Holds A w L J S a d v l x)
    (c : Masks u K T) (e : Tight A w L J S K T) :
    Oriented K v (replace (revision n r p v l u x)) := by
  obtain ⟨C,s,m,q,_⟩ := b.form
  obtain ⟨B,k,y,_⟩ := m.pivot b.cost e
  have t := Flip.correct (b.names.valid b.mask c m q e) k y.alt
  intro j
  have m₀ := h j
  rw [b.names.tip,q.color] at m₀
  rw [b.names.tip,replace]
  dsimp only
  simp only [t.color,Spin.switched,List.mem_reverse,used_iff,mem_symmDiff,← m₀]
  cases s (a.leg (j,false)) <;> by_cases v : j ∈ K <;> simp [v]

end NR53.Branched.Restart
