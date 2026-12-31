import NR53.LeadPass
import NR53.RestitchAfter
import NR53.LeadPlaced
import NR53.LeadMarked

/-! The old signs read from the actual tableau give the price sides of the run. On the real axes only the real part of the pivot set can flip a sign. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff

section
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
variable {m₀ : Bool} {t : Replace.Packet F}

theorem signs_after (f : Archived a α q x m₀ t) (g : Holds A w L J S a d v l x)
    (c : Masks u K T) (e : Tight A w L J S K T) :
    let Y := revision n r p v l u x
    (∃ P₀ A₀ H, Postorder.Prepared (orderJob Y t) (Equiv.refl (Fin n))
      m₀ α (leafFees n x) q (shades n x) P₀ A₀ H (a.order (J ∆ K)) (a.cuts T)) ∧
    (∀ i ∈ α.zone, shades n (replace Y) i =
      Restitch.sideAt (a.order (J ∆ K)) (shades n x) i) := by
  obtain ⟨C,b,m,z,_⟩ := g.form
  obtain ⟨B,k,y,_⟩ := m.pivot g.cost e
  let Y := revision n r p v l u x
  have h : Flip.Encodes (replace Y).1 B (Spin.switched b (a.used (J ∆ K) T).reverse) :=
    Flip.correct (g.names.valid g.mask c m z e) k y.alt
  obtain ⟨P₀,A₀,H₀,_,j⟩ := f.prepare g c e m z
  have s : shades n x = signs b := congrArg signs (funext z.color)
  have s' : shades n (replace Y) = Spin.twist (a.used (J ∆ K) T) (signs b) := by
    unfold shades
    rw [funext h.color,side_change]
  refine ⟨⟨P₀,A₀,H₀,s.symm ▸ j⟩,?_⟩
  intro i a'
  rw [s,s',Layout.used,← Spin.twist_old (show i ∉ a.cuts T from fun v => j.outside i v a')]
  simp [Restitch.sideAt,Spin.onSide,Spin.twist]

end

/-! The local relabeling and the cleaned file are existential witnesses. Neither is needed as an input to the program on runs. -/
section
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Shrink F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {side₀ : Fin n → Bool} {γ : Spin.Structure (Fin m)}
  {y : Package F} {M : Form F (Fin m → F)} {A₂ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {P₂ : FamilyOut F (Fin m)} {c : Mem F} {root : Mem ℕ}
open Spin.Crop
variable {z : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}
variable {D : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {Z W : List (Fin n)}
  {b : Bool}

set_option maxHeartbeats 1100000 in
theorem Locates.traced (u : Locates z.1 a f₀)
    (lit : ∀ j, z.2.1.1.2.1 (a.unit j).val = true)
    (gray : ∃ b, ∀ j : ↥S, z.2.1.1.2.1 (f₀ (.inr j,true)).val = b)
    (al : Aligned a α)
    (b' : Rebuilt A w L J S l (clean (package (copy z))))
    (d : Postorder.Prepared D g₀ b α π q s P₀ A₀ H Z W)
    (pack : orderTag n z.2.2 = D.next g₀)
    (play : Restitch.Played (orderTag n z.2.2) α.zone (leafFees n z.2.1))
    (side : ∀ i ∈ α.zone, shades n z.2.1 i = Restitch.sideAt Z s i) :
    ∃ (m : ℕ) (e : Fin m ↪ Fin n),
      Restitch.Traced (D.session g₀) s Z (clean (package (copy z))).1 e α.zone := by
  obtain ⟨m,τ,e,t,_⟩ := u.place lit gray w J
  exact ⟨m,e,t.traced al b' d pack (t.priority al play) side⟩

end

/-! The trace requested by the run proof exists after every legal tight exchange. It is built from the logical sequential result. -/
section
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
variable {m₀ : Bool} {t : Replace.Packet F}

set_option maxHeartbeats 1800000 in
theorem traced_after (f : Archived (layout τ) α q x m₀ t)
    (g : Holds A w L J S (layout τ) d v l x) (c : Masks u K T)
    (e : Tight A w L J S K T) (h : Filed τ C s z)
    (tw : Twin (layout τ) (shades n x)) (co : Colors τ x) :
    let Y := revision n r p v l u x
    let y := transition (Y,t)
    let D := orderJob Y t
    let Z := (layout τ).order (J ∆ K)
    (∃ P₀ A₀ H, Postorder.Prepared D (Equiv.refl (Fin n))
      m₀ α (leafFees n x) q (shades n x) P₀ A₀ H Z ((layout τ).cuts T)) ∧
    (∃ (m : ℕ) (a' : Fin m ↪ Fin n),
      Restitch.Traced (D.session (Equiv.refl (Fin n))) (shades n x) Z
        (refresh (request r p z v u y)).1 a' α.zone) := by
  obtain ⟨⟨P₀,A₀,H₀,j⟩,side⟩ := signs_after f g c e
  refine ⟨⟨P₀,A₀,H₀,j⟩,?_⟩
  obtain ⟨q',r',_⟩ := f.change g c e
  obtain ⟨unit,t₀,gray⟩ := co
  let y := transition (revision n r p v l u x,t)
  have b := locates (y:=y) h g.names c e.sub
  have lit (j : ↥T) : y.1.1.2.1 (((layout τ).restrict e.sub).unit j).val = true :=
    (stable g c e (not_unit _ _ e.sub j)).trans (unit ⟨j.val,e.sub j.property⟩)
  have gray' (j : ↥T) : y.1.1.2.1 (injectName τ e.sub (.inr j,true)).val = t₀ :=
    (stable g c e (not_gate τ _ _ ⟨j.val,e.sub j.property⟩)).trans (gray _)
  have r₀ := b.rebuild lit ⟨t₀,gray'⟩ (g.next c e) r'.1 (g.twins tw c e)
  exact b.traced lit ⟨t₀,gray'⟩ r'.1.sites r₀.1 j rfl (f.played g c e) side

/-! Every ground state and tight answer give a job with the same-side reuse property on all marked runs. The witness archive lives only in the specification. -/
section
open Postorder
variable {D Y : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {u₀ : Fin n ≃ Fin Y.width}
  {Z W : List (Fin n)} {cut len : ℕ → ℕ} {lag : Grid ℤ}

def Licensed (D : Postorder.Job F) (g₀ : Fin n ≃ Fin D.width) (s : Fin n → ℤ)
    (Z : List (Fin n)) : Prop :=
  ∃ b α π q P₀ A₀ H W, Postorder.Prepared D g₀ b α π q s P₀ A₀ H Z W ∧
    ∀ (Y : Postorder.Job F) (u₀ : Fin n ≃ Fin Y.width) (cut len : ℕ → ℕ) (lag : Grid ℤ),
      Runs D g₀ Y u₀ cut len lag →
      Restitch.MarkedRuns (D.archive g₀) s Y.count cut len →
      Reuses D g₀ s Z Y.count cut len

end

end

end NR53.Branched.Restart
