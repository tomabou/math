import NR53.WideLabReleaseInput
import NR53.WideLabReleaseMoves
import NR53.DunlinPairBoth
import NR53.WideLabUpperFace
import NR53.ContactProduct

/-! Couple the release to the charged log and its unmodified interval product. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Restore
open Branched Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Branched.Shrink F}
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
open Ledger.Masks
variable {σ : Script} {u u₀ : Grid F} {grades : ℕ → ℤ}
open Branched.Rescan.Period.Bound
variable {cap age : ℕ} {η : Spin.Structure (Fin m)} {j₀ : Fin m}
  {lit₀ : Fin m → Bool}
open Postorder.Split Contacts.Remap
variable {U : Copy F} {D : Table} {addr : Mem ℕ}
  {z₀ : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}
  {ι : Type*} {δ : ℝ} {cost : ι → ℝ}

theorem grant {z₀ : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}
    (z : Installed σ u (copy z₀).1 α q a A w L J l)
    (pos : Locates z₀.1 a f₀)
    (lit : ∀ j, z₀.2.1.1.2.1 (a.unit j).val = true)
    (gray : ∃ b, ∀ j : ↥S, z₀.2.1.1.2.1 (f₀ (.inr j,true)).val = b)
    (d : Visible a V (leafBits n z₀.2.1) cap age α)
    (good : Correct σ.1)
    (b : Deferred.Marks (σ.session n u) grades 0 σ.count α.zone (shades n z₀.2.1))
    (p : Script.Regular σ (shades n z₀.2.1) grades)
    (t : σ.Match n u u₀) (j : z₀.2.1.2 = σ.prices)
    (g : ∀ i, shades n z₀.2.1 (a.leg (i,false)) = 1 ↔ i ∈ J) :
    Granted A w L J V S l (input z₀ σ u₀) cap age := by
  obtain ⟨h,y,b₀⟩ := finalize z pos lit gray d good b p
  have r := Script.partition good z.played.size t h
  have e : z₀.2.2 = σ.refreshed n u := z.played.archived
  have k : (input z₀ σ u₀).file = z₀ :=
    Prod.ext rfl (Prod.ext (Prod.ext rfl j.symm) ((Script.unpack_eq good r).trans e.symm))
  have v : Divided (copy z₀).1 σ.cuts := by
    change Runs.Blocks z₀.2.2.1 (fun i => (z₀.2.2.2.1.2 i).1) σ.cuts
    rw [e]
    exact Script.divided good r
  obtain ⟨u₁,v₁⟩ := patched y v
  have s : Runs.Short.Sound (copy z₀).1 σ.cuts (σ.addresses u₀) := by
    refine ⟨u₁,reserved pos (by rw [e];rfl),?_⟩
    change Pages.Compressed.Tracks z₀.2.2 _ _
    rw [e]
    exact Script.tracked good r

  refine ⟨⟨good,Script.width_pos r,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    simp only [Input.result,Input.tag,k]
  · exact s
  · exact v₁
  · exact oriented pos g
  · exact b₀.trans_eq z.played.size.symm
  · change z₀.2.2.1 = σ.count
    rw [e]
    rfl
  exact spans_good (U:=copy z₀) s

/-! The reorder at a virtual border preserves the real pair condition independently of the chosen orientation. -/
section
variable {X Y : Upper (Fin n)} {R : Fin n → Fin n → Prop}
  {V₀ : Type} [Fintype V₀] [DecidableEq V₀] {Γ : V₀ → Spin.Structure (Fin n)}
  {G₀ : Finset V₀}

def pairs (R : Fin n → Fin n → Prop) : Upper (Fin n) → Prop
  | .real a => a.Pairs R
  | .cut _ _ => True
  | .merge l r => pairs R l ∧ pairs R r
  | .rise _ a => pairs R a

theorem order_iff (v : Filled Γ X α G₀) :
    α.Pairs R ↔ pairs R X ∧ ∀ g ∈ G₀, (Γ g).Pairs R := by
  induction v with
  | real => simp [pairs]
  | cut => simp [pairs,Spin.Structure.Pairs]
  | merge _ _ _ a b =>
    rw [Spin.Structure.Pairs,pairs,a,b]
    simp only [mem_union]
    grind
  | rise _ a => exact a

theorem pairs_iff (u : Upper.Align.Motion X Y) : pairs R X ↔ pairs R Y := by
  induction u with
  | stay => rfl
  | next _ _ a b => exact a.trans b
  | join _ _ a b => exact and_congr a b
  | lift _ a => exact a
  | unit => simp [pairs,Spin.Structure.Pairs]
  | rotate => simp [pairs,and_assoc]
  | trade => simp [pairs]

end

/-! Restoring the same selected labels in a different order cannot change the true contact form. -/
section
variable {X Y : List (Fin n)} {Ω Ω' : Set (Fin n)} {a₀ t₀ : ℤ}
  {q' : Fin n → ℤ} {M₀ : Form F (Fin n → F)}

theorem same_form (a : Restored α Ω π s t a₀ t₀ H A₀ X q D₀)
    (b : Restored β Ω' π s t a₀ t₀ H A₀ Y q' M₀)
    (h : ∀ i, i ∈ X ↔ i ∈ Y) : D₀ = M₀ := by
  have r := (List.perm_ext_iff_of_nodup a.nodup b.nodup).mpr h
  obtain ⟨u,m,v⟩ := (Upper.toggle_perm (F:=F) r).inverse
  apply Contacts.vac_unique
  intro x
  apply mul_right_cancel₀ a.nonzero
  rw [← a.equation,v,v,map_smul,map_smul,map_smul,smul_eq_mul,
    map_smul,map_smul,map_smul,smul_eq_mul,b.equation]
  ring

theorem same_twist (t : Fin n → ℤ) (h : ∀ i, i ∈ X ↔ i ∈ Y) :
    twist X t = twist Y t := by
  funext i
  simp only [twist,h]

end

/-! A true board, a real labeling, and both row tests are sufficient to issue the physical file. -/
def issue (n r p : ℕ) (v : Addr) (l : Ordinary.Answer) (b : Flip.Board F)
    (σ : Script) (u₀ : Grid F) : Input F :=
  (labels n r p v l,b,σ,u₀)

structure Stamp (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (S : Selection r) (l : Ordinary.Answer) (τ₀ : Reprice.Task (Ordinary.Name p S) n)
    (v : Addr) (C : Matrix (Fin n) (Fin n) F) (s π : Fin n → ℤ)
    (side₀ : Fin n → Bool) : Prop where
  listed : Branched.Names (Branched.layout τ₀) v
  marks : ∀ i : Fin n, v.2.1 i.val = (Recording.label τ₀ i).val
  mask : Branched.Masks l J S
  fees : Rates (Branched.layout τ₀) J w L π
  twin : Twin (Branched.layout τ₀) s
  basis : BaseForm A J S (Branched.layout τ₀) C
  lit : ∀ j, side₀ (Units τ₀ j) = true
  gray : ∃ b, ∀ j : ↥S, side₀ (gate τ₀ j) = b
  orientation : ∀ i, s ((Branched.layout τ₀).leg (i,false)) = 1 ↔ i ∈ J

/-! The saved responses pay for a properly oriented restart, with exactly the physical grid that was read. -/
section
variable {τ₀ : Reprice.Task (Ordinary.Name p S) n} {board : Flip.Board F}

theorem Stamp.publish (g : Stamp A w L J S l τ₀ v C s π side₀)
    (j : Branched.Aligned (Branched.layout τ₀) α) (ys : α.uniform s)
    (f : Flip.Encodes board C side₀) (paint : Branched.signs side₀ = s)
    (away : ∀ i ∉ α.zone, q i = π i)
    (d : Visible (Branched.layout τ₀) V side₀ cap age α)
    (count : σ.count = α.nodes) (width : σ.width = n)
    (pr : ∀ i : Fin n, σ.prices i.val = π i)
    (sv : Saved (σ.session n u) α π q s C)
    (good : Correct σ.1)
    (b : Deferred.Marks (σ.session n u) grades 0 α.nodes α.zone s)
    (r₀ : Script.Regular σ s grades) (z : σ.Match n u u₀) :
    Granted A w L J V S l (issue n r p v l board σ u₀) cap age := by
  let j₀ := submit n r p v l board σ u
  have h : Installed σ u (copy j₀).1 α q (Branched.layout τ₀) A w L J l :=
    install v j g.listed g.mask g.fees ys g.twin away g.basis f paint (funext pr)
      count width rfl pr sv
  have e : leafBits n j₀.2.1 = side₀ := funext f.color
  have y : shades n j₀.2.1 = s := (congrArg Branched.signs e).trans paint

  have f₀ : Locates j₀.1 (Branched.layout τ₀) τ₀.place.toEmbedding :=
    locates g.listed g.mask g.marks
  refine grant (grades:=grades) h f₀ ?_ ?_ ?_ good ?_ ?_ z rfl ?_
  · intro k
    exact (f.color _).trans (g.lit k)
  · obtain ⟨c,a⟩ := g.gray
    exact ⟨c,fun k => (f.color _).trans (a k)⟩
  · rwa [e]
  · rwa [count,y]
  · rwa [y]
  rw [y]
  exact g.orientation

end

end NR53.Wedge.Spin.Deferred.Ledger.Restore
