import NR53.InitLabPeriodStripAt
import NR53.InitLabPeriodDirectoryProgram

/-! The exposed forest, with its true physical matrix and top labels, is obtained from the actual saved cabinet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}

section

structure Physical (w : Casting n m) (c : Stock F) (a : Fin n → Fin n)
    (s p : Fin n → ℤ) (L : Set (Fin n))
    (Q : Fin n → Tagged F (Fin n) (Fin (m+n))) (t₁ : Palette n m)
    (C D : Matrix (Fin n) (Fin n) F) (f : Fin n → Fin n → F)
    (x : Cabinet F) : Prop where
  width : c.1.1.1 = n
  cast : Casts w c t₁ (startPrices (piles n (c.strip x)) a p) s
  scenes : ∀ k ∈ centers a L, Depicted c t₁ s p (piles n x) k (part a k) (Q k)
  board : Phys.View C w.root (piles n x) a D f
  depth : ∀ i, TrueDepth (piles n x i)
  roots : ∀ i ∈ L, savedName (piles n x i) (a i).val 0 = (w.root i).val
  alive : ∀ i, i ∈ L ↔ a i ∈ L
  outside : ∀ i ∉ L, c.virtual i.val ≠ true
  still : ∀ i ∉ L, (piles n x i).2.1 = 0
  odd : ∀ i, s i % 2 = 1

namespace Physical
variable (r : Physical w c a s p L Q t₁ C D f x₀)
include r

theorem encodes (e : j ∈ centers a L) :
    EncodedBy c (piles n x₀) j (part a j) (piles n (c.strip x₀)) := by
  apply Stock.strip_encodes r.width r.cast
  intro i g
  have v : a i = j := g
  rw [← v]
  exact r.roots _ ((r.alive i).mpr (v.symm ▸ e.1))

theorem sketch (e : j ∈ centers a L) :
    Sketch c t₁ s p (piles n (c.strip x₀)) j (part a j) (Q j) :=
  ⟨_,r.scenes _ e,fun i _ => r.depth i,r.encodes e⟩

theorem pins (i) (g : i ∈ L) :
    savedName (piles n (c.strip x₀) i) (a i).val 0 = (w.root i).val := by
  have e : a i ∈ centers a L := ⟨(r.alive _).mp g,r.board.fixed i⟩
  have v := (r.scenes _ e).names r.cast.real (fun i _ => r.depth i) (r.encodes e) i rfl
  exact v.symm.trans (r.roots _ g)

theorem view : Phys.View C w.root (piles n (c.strip x₀)) a D f := by
  refine ⟨r.board.fixed,?_,r.board.cross⟩
  intro j h
  have t := r.board.trees j h
  by_cases y : j ∈ L
  · have d : j ∈ centers a L := ⟨y,h⟩
    exact (r.scenes j d).tree_of_clip r.cast.real r.odd
      (fun i _ => r.depth i) (r.encodes d) t
  apply t.change _ (fun _ _ => rfl)
  intro i m
  have e : i ∉ L := fun z => y ((show a i = j from m) ▸ (r.alive _).mp z)
  rw [Stock.strip_real r.width (r.outside _ e)]
  exact Or.inr (Pile.Same.refl _)

end Physical

end

/-! Prepare the mixed postorder directly from the same cabinet and the issued tagged roots. -/
section
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}

namespace Stock

def scope (R : Hubs D₀ G) (S : Set G) := {i | R.ofAxis i ∈ S}

theorem roll_shows (c : Stock F) (z : Stacked R x₀ pieces) :
    Roll.Shows (Roll.layer (c.strip x₀)) (Front.paint n x₀.1.1)
      (axisPrice n x₀) (piles n (c.strip x₀)) (Wedge.home R) := by
  refine ⟨z.root.data.length,?_,z.root.data.hub,fun _ => rfl,fun _ => Pile.Same.refl _⟩
  intro i
  simp [Front.paint,Hubs.side,small,Roll.layer,strip]
  rfl

theorem Multiple.staged (u : Multiple δ p₀ H N d c x₀ t₁ γ R S₀ Q₀)
    (z : Stacked R x₀ pieces) (v : c.Present x₀ R γ d m N)
    (cfg : Casts w c t₁ (leafPrice n (c.strip x₀)) (Front.paint n x₀.1.1))
    (y : Phys.View C w.root (piles n x₀) (Wedge.home R) D₀.B f)
    (pins : ∀ i ∈ scope R S₀,
      savedName (piles n x₀ i) (Wedge.home R i).val 0 = (w.root i).val)
    (outside : ∀ i ∉ scope R S₀, c.virtual i.val ≠ true)
    (still : ∀ i ∉ scope R S₀, (piles n x₀ i).2.1 = 0) :
    Physical w c (Wedge.home R) (Front.paint n x₀.1.1) (axisPrice n x₀)
      (scope R S₀) (fun i => Q₀ (R.ofAxis i)) t₁ C D₀.B f x₀ := by
  refine ⟨v.size,?_,?_,y,v.depth_valid,pins,?_,outside,still,u.odd⟩
  · rw [leafPrice,show currentPin n (c.strip x₀) = Wedge.home R from
      (Phys.printed z.root.data).1] at cfg
    exact cfg
  · intro j e
    have h := (u.data (R.ofAxis j) e.1).depicted
    rw [show R.hub (R.ofAxis j) = j from e.2] at h
    rw [Phys.Reader.segment R e.2]
    exact h
  intro i
  simp only [scope,Set.mem_ofPred_eq,Wedge.home,R.own]

end Stock

/-! The full-price image, including every admissible weight, accompanies the support description at the forest root. -/
section

set_option maxHeartbeats 900000 in
theorem Paper.matching (cfg : Casts w c t₁ (startPrices g a p) s)
    (m : Phys.View C w.root g a D f)
    (intra : ∀ i j, a i = a j → D i j = 0) (t : ∀ i, TrueDepth (g i))
    (e : ∀ i, i ∈ L ↔ a i ∈ L) (d : ∀ i ∉ L, (g i).2.1 = 0)
    (o : ∀ i, s i % 2 = 1) (q : Roll.Shows z s p g a)
    (roots : ∀ i ∈ L, savedName (g i) (a i).val 0 = (w.root i).val)
    (y : ∀ k ∈ centers a L, Sketch c t₁ s p g k (part a k) (Q k)) :
    ∃ X P A₀, Screen w c a (startPrices g a p) p s L (Use Q (centers a L)) C D z X P A₀ ∧
      Parallel P (Recover.forget (Use Q (centers a L))) := by
  have f (k) (_ : k ∈ centers a L) : Past g (startPrices g a p) p k (part a k) := by
    intro i h'
    rw [startPrices,show a i = k from h']
    exact ⟨t _,rfl⟩
  have l : a ⁻¹' centers a L = L := Set.ext fun i =>
    ⟨fun g => (e _).mpr g.1,fun b => ⟨(e _).mp b,m.fixed i⟩⟩
  have c₀ : Covers z a p g (centers a L) := by
    refine ⟨q.size,fun i _ => q.head i,fun i _ => q.price i,fun i _ => q.saved i,?_⟩
    intro i b
    rw [(q.saved _).height]
    exact d _ (fun h => b ⟨(e _).mp h,m.fixed i⟩)
  have pins (k) (h : k ∈ centers a L) (i) (u : i ∈ part a k) :
      savedName (g i) k.val 0 = (w.root i).val := by
    have u : a i = k := u
    rw [← u]
    exact roots i ((e i).mpr (u.symm ▸ h.1))
  obtain ⟨j,y₀⟩ := Paper.records (b₀:=Collect.start z) cfg o c₀ y
    (fun k h => m.trees k h.2) pins f (Nat.lt_succ_self _)
  rw [l] at j
  obtain ⟨_,X,P,A₀,len,rfl,b,h₀,h₁,k₀,par,s₀,ch⟩ := j
  have g₀ : (extract z).1 = X.nodes := by
    change 0 + X.nodes = (extract z).1 at len
    rwa [zero_add,eq_comm] at len
  have k := k₀ _ (.refl _)
  have h := k.taped.built
  have u₀ := whole m e d h.confined s₀
  refine ⟨X,P,A₀,⟨k,g₀,?_,rfl,b,h₀,h₁,fun i f => original_base (t _) (d _ f) _ _ _,
    fun _ _ f => intra _ _ (h₀ _ _ f),?_,ch⟩,par⟩
  · change (result z).2 + 0*(2*n+8) = (extract z).1*(2*n+8)+n+3 at y₀
    simpa [g₀] using y₀
  intro v
  ext i j
  exact (u₀.project h.confined.one _ (Set.mem_univ i) (Set.mem_univ j)).trans
    (restore_entry m intra v _ _)

namespace Physical
variable (r : Physical w c a s p L Q t₁ C D f x₀)
include r

theorem matching (intra : ∀ i j, a i = a j → D i j = 0)
    (layer : Roll.Shows z s p (piles n (c.strip x₀)) a) :
    ∃ X P A₀, Screen w c a (startPrices (piles n (c.strip x₀)) a p) p s L
      (Use Q (centers a L)) C D z X P A₀ ∧
      Parallel P (Recover.forget (Use Q (centers a L))) := by
  refine Paper.matching r.cast r.view intra (Stock.strip_depth r.width r.depth)
    r.alive ?_ r.odd layer r.pins (fun k h => r.sketch h)
  intro i h
  rw [Stock.strip_real r.width (r.outside _ h)]
  exact r.still _ h

end Physical

end

/-! Every admissible group answer has its exact physical choice in the exposed operator built from the clipped packet. -/
namespace Stock

theorem same_roots :
    Use (fun i => Q₀ (R.ofAxis i)) (centers (Wedge.home R) (scope R S₀)) = Use Q₀ S₀ := by
  funext J b u x y
  apply propext
  constructor
  · intro r
    refine BundleTags.rename r (f:=R.ofAxis) (fun _ v => v.1) ?_ (fun _ _ => rfl)
    intro i h j g e
    exact h.2.symm.trans ((congrArg R.hub e).trans g.2)
  intro r
  refine BundleTags.rename r (f:=R.hub) ?_ ?_ ?_
  · intro j h
    refine ⟨?_,?_⟩
    · change R.ofAxis (R.hub j) ∈ S₀
      rwa [R.own]
    rw [Wedge.home,R.own]
  · intro i _ j _ h
    simpa only [R.own] using congrArg R.ofAxis h
  intro i _
  rw [R.own]

set_option maxHeartbeats 700000 in
theorem Multiple.screen (u : Multiple δ p₀ H N d c x₀ t₁ γ R S₀ Q₀)
    (z : Stacked R x₀ pieces) (v : c.Present x₀ R γ d m N)
    (cfg : Casts w c t₁ (leafPrice n (c.strip x₀)) (Front.paint n x₀.1.1))
    (y : Phys.View C w.root (piles n x₀) (Wedge.home R) D₀.B f)
    (pins : ∀ i ∈ scope R S₀,
      savedName (piles n x₀ i) (Wedge.home R i).val 0 = (w.root i).val)
    (outside : ∀ i ∉ scope R S₀, c.virtual i.val ≠ true)
    (still : ∀ i ∉ scope R S₀, (piles n x₀ i).2.1 = 0) :
    ∃ X P A₀, Screen w c (Wedge.home R) (leafPrice n (c.strip x₀))
      (axisPrice n x₀) (Front.paint n x₀.1.1) (scope R S₀) (Use Q₀ S₀) C D₀.B
      (Roll.layer (c.strip x₀)) X P A₀ ∧ Parallel P (Recover.forget (Use Q₀ S₀)) := by
  have r := u.staged z v cfg y pins outside still
  obtain ⟨X,P,A₀,a,b⟩ := r.matching
    (fun i j h => z.clean i j ((home_iff _ _ _).mp h)) (roll_shows c z)
  rw [leafPrice,show currentPin n (c.strip x₀) = Wedge.home R from (Phys.printed z.root.data).1]
  rw [same_roots] at a b
  exact ⟨X,P,A₀,a,b⟩

theorem hidden_exact (r : Screen w c a π p s L A C D z X P A₀)
    (outside : ∀ i ∉ L, c.virtual i.val ≠ true) (i : Fin n) :
    c.virtual i.val = true ↔ i ∈ X.hidden := by
  rw [r.lower.cuts,r.cover]
  exact ⟨fun h => ⟨Classical.byContradiction (fun v => outside i v h),h⟩,And.right⟩

end Stock

end

end NR53.Branched.Rescan.Period
