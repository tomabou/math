import NR53.RestartWords
import NR53.RestartFamily
import NR53.RefillCell

/-! Every possible query on the rebuilt state has exactly the prescribed feasible weights. Both implications are proved using the physically read matrix. -/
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
  {i j k : Fin n} {a : ↥S} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

theorem Global.meaning (z : Global τ x α q P₀ A₀ H f G)
    (e : Rates (layout τ) J w L (leafFees n x.table))
    (m : BaseForm A J S (layout τ) (topForm H A₀)) :
    Meaning z.hubs (outputs f G) (dummyRow τ) (mate τ) (gate τ) A w J := by
  intro T y v
  have d : matrixForm (family τ H f).form = H := matrix_read H
  rw [d]
  constructor
  · rintro ⟨a,b,c⟩
    obtain ⟨u,t⟩ := (z.meaning_join v a).mpr b
    obtain ⟨X,r,h,_,rfl⟩ := (z.built.reads v u a).mp t
    obtain ⟨V,g⟩ := z.perm r
    exact ⟨_,(m.test V T y).mp ((z.test r g T).mp c),h.symm.trans (cost_perm e g)⟩
  · rintro ⟨K,b,rfl⟩
    obtain ⟨X,r,g⟩ := z.ordered (J ∆ K)
    have w := cost_perm e g
    rw [symmDiff_symmDiff_cancel_left] at w
    have p := m.test (J ∆ K) T y
    rw [symmDiff_symmDiff_cancel_left] at p
    refine ⟨_,(z.meaning_join _ _).mp ?_,(z.test r g T).mpr (p.mpr b)⟩
    exact ⟨_,(z.built.reads _ _ _).mpr ⟨_,r,w,rfl,rfl⟩⟩

/-! Build the search input from the last block, the three scan projections and the individually marked dummy coordinates. No proof object appears in the output. -/
section

def board (x : Refill.File F) (c : Mem F) : Front.Data F :=
  ((x.width,x.rows),x.heads,x.blocks x.count,c)

def depot (x : Refill.File F) (v : Addr) (c : Mem F) : Depot F :=
  (((board x c,x.fees),v.2.2),x.towers)

def surface (x : Refill.File F) (v : Addr) (c : Mem F) : Surface F :=
  (depot x v c,x.table,v)

def Marks (τ : Reprice.Task (Ordinary.Name p S) n) (c : Mem F) :=
  ∀ i : Fin n, c i.val = if dummyRow τ i then 1 else 0

theorem side_eq (n d : ℕ) : side (small n d) = rowBits n d := by
  funext i
  simp [side,rowBits]

theorem paint (x : Refill.File F) (v : Addr) (c : Mem F) (n : ℕ) :
    Front.paint n (start (depot x v c) 0).1.1 = tones n x.rows := by
  change signs (side (small n x.rows)) = _
  rw [side_eq]
  rfl

def UniformGate (τ : Reprice.Task (Ordinary.Name p S) n) (d : ℕ) :=
  ∃ b, ∀ a, rowBits n d (gate τ a) = b

namespace Global
variable (z : Global τ x α q P₀ A₀ H f G) {c : Mem F}
include z

theorem line (i : Fin n) : x.line i.val = x.cell i.val x.count :=
  tab_in _ _ (i.isLt.trans_eq z.size.symm)

theorem head (i : Fin n) : x.heads i.val = (f i).val := by
  rw [Refill.File.heads,tab_in _ _ (i.isLt.trans_eq z.size.symm),z.line]
  exact (z.live i).head

theorem fee (i : Fin n) : x.fees i.val = q i := by
  rw [Refill.File.fees,tab_in _ _ (i.isLt.trans_eq z.size.symm),z.line]
  exact (z.live i).price

theorem tower (i : Fin n) : x.towers i.val = x.pile n x.count i := by
  rw [Refill.File.towers,tab_in _ _ (i.isLt.trans_eq z.size.symm),z.line]
  rfl

theorem price : evalAt n x.fees = q := funext z.fee

theorem decode : piles n (start (depot x v c) 0) = x.pile n x.count := funext z.tower

theorem root (a : Marks τ c) (g : UniformGate τ x.rows) : InputOK z.hubs (board x c) := by
  refine ⟨z.size,z.small,z.head,fun _ _ => z.next.get z.legal (y:=board x c) rfl rfl
    (Set.mem_univ _) (Set.mem_univ _),a,?_,?_⟩
  · rw [side_eq]
    intro i j h
    have e := (z.legal i j h).2
    change rowBits n x.rows j = !(rowBits n x.rows i)
    cases u : rowBits n x.rows i <;> cases v : rowBits n x.rows j <;>
      simp [tones,signs,u,v] at e ⊢
  · obtain ⟨b,h⟩ := g
    refine ⟨b,?_⟩
    rw [side_eq]
    intro i u
    have t : dummyRow τ i := Classical.byContradiction (fun e => u (z.gates.offGate _ e))
    obtain ⟨k,rfl⟩ := t
    exact h _

theorem stacked (a : Marks τ c) (g : UniformGate τ x.rows) :
    Stacked z.hubs (start (depot x v c) 0) (outputs f G) := by
  refine ⟨⟨z.root a g,?_,?_,?_⟩,?_,?_⟩
  · intro i j t
    change 0 ≤ x.fees i.val + x.fees j.val
    rw [z.fee,z.fee]
    exact (z.legal i j t).1
  · intro i t
    have b : dummyRow τ i := Classical.byContradiction (fun e => t (z.gates.offGate _ e))
    change 0 ≤ (0:ℤ) + x.fees i.val
    rw [z.fee,z.quiet _ b,add_zero]
  · intro i
    change tint (x.fees (f i).val) = tint (x.fees i.val)
    rw [z.fee,z.fee]
    apply Fin.ext
    change (q (f i) % 2).toNat = (q i % 2).toNat
    rw [(z.part _ (z.fixed i)).tint i rfl]
  · exact fun _ _ t => z.same (congrArg Subtype.val t)
  · rw [paint,z.decode]
    exact z.price.symm ▸ z.loaded

end Global

end

end NR53.Branched.Restart
