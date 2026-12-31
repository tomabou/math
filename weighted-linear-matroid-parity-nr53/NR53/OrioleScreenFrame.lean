import NR53.MerlinCastActual
import NR53.PetrelStepFeed
import NR53.InitLabPeriodStaged
import NR53.OrioleExitTight

/-! A singleton and its dummy are one leaf in the physical forest. Outside the working zone the wave uses two separate fixed addresses. -/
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
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}
open NR53.Branched.UpperFile Ordinary Recovery.Extract Substitute.Pool
variable {u₀ : Mem ℕ} {y₀ : Tableau F} {r : ℕ} {l : Answer} {b : Addr}
  {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {k₀ : ℕ}
  {e₀ : ↥(chosen r l.2) → Fin n} {v : Recovery.Extract.Readout F} {o : NR53.Interval.Request F}
  {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}

section
open Packing
variable {opt : ℕ × ℕ × Bool} {machine : Stock.Engine F k₀ δ}
  {q : Selection r} {ℓ : Layout m q n} {T₁ : Set (Fin n)}
variable {ρ : Fin n → Fin n}

def isolate (L : Set (Fin n)) (a : Fin n → Fin n) (i : Fin n) :=
  if i ∈ L then a i else i

theorem isolate_fixed (h : ∀ i, root (root i) = root i) (i) :
    isolate L root (isolate L root i) = isolate L root i := by
  unfold isolate
  split_ifs <;> simp_all only

theorem isolate_preimage (u : j ∈ L) (h : isolate L root i = j) : root i = j := by
  unfold isolate at h
  split at h
  · exact h
  next v => exact (v (h.symm ▸ u)).elim

theorem isolate_pair (g : Refill.localName root j i) (u : j ∈ L) (w : i ∈ L) :
    Refill.localName (isolate L root) j i := by
  refine ⟨?_,?_,fun k y => g.2.2 k (isolate_preimage u y)⟩
  · rw [isolate,ite_eq_left u,g.1]
  rw [isolate,ite_eq_left w,g.2.1]

theorem isolate_pairs (g : α.Pairs (Refill.localName root)) (q : α.zone ⊆ L) :
    α.Pairs (Refill.localName (isolate L root)) := by
  induction α with
  | void => trivial
  | pair j i => exact isolate_pair g (q (Or.inl rfl)) (q (Or.inr rfl))
  | merge _ _ f h => exact ⟨f g.1 (fun _ l => q (Or.inl l)),h g.2 (fun _ l => q (Or.inr l))⟩
  | stretchBy _ _ h => exact h g q

/-! Keep the original pin function on the tape and isolate only the owner table. This preserves every fibre tested by the upper solver. -/
theorem isolate_labels (g : Refill.Labels root ρ X) (q : X.zone ⊆ L)
    (cl : ∀ i ∈ L, root i ∈ L) :
    Refill.Labels (isolate L root) ρ X := by
  induction X with
  | real α => exact isolate_pairs g q
  | cut l α =>
    intro j h
    have t : isolate L root j = root j := ite_eq_left (q h)
    refine ⟨t.trans (g j h).1,fun i => ?_⟩
    rw [t]
    refine ⟨fun b => ?_,fun b => ((g j h).2 _).mpr (isolate_preimage (cl j (q h)) b)⟩
    rw [isolate,ite_eq_left (q b)]
    exact ((g j h).2 _).mp b
  | merge _ _ f h =>
    exact ⟨f g.1 (fun _ l => q (Or.inl l)),h g.2 (fun _ l => q (Or.inr l))⟩
  | rise _ _ h => exact h g q

end

/-! The retained postorder and the physical board together form the initial empty-mask wave. No freshly computed table is assumed. -/
def openWave (n : ℕ) (c : Stock F) (z : Layer F) (y : Tableau F) (u : Mem ℕ) :
    Wave F :=
  ((((n,y.1.2),y.2),Phys.Reader.Collect.extract z),(u,c.virtual),noneChosen,noneChosen)

theorem Screen.wave (h : Screen w c a π p (signs γ) L A C D z X P A₀)
    (v : Alt D) (direct : Legal p (signs γ) (matrixForm v))
    (board : Flip.Encodes y₀.1 C γ) (prices : ∀ i : Fin n, y₀.2 i.val = π i)
    (names : ∀ i, u₀ i.val = (isolate L w.root i).val)
    (cl : ∀ i ∈ L, w.root i ∈ L)
    (outside : ∀ i ∉ L, c.virtual i.val ≠ true)
    (fixed : ∀ i, w.root (w.root i) = w.root i) :
    Wave.Ready (openWave n c z y₀ u₀) false X (isolate L w.root) w.root π p γ P A₀ (matrixForm v) ∅ [] := by
  have b : Flip.Encodes (n,y₀.1.2) (Spin.physical (forestForm (matrixForm v) A₀)) γ := by
    rw [h.stored v]
    exact ⟨rfl,board.color,board.row,board.alt,board.graded⟩
  exact ⟨h.tape,h.length,h.lower.uniform,direct,h.openAt v,b,prices,names,
    Stock.hidden_exact h outside,fun _ => iff_of_false Bool.false_ne_true id,
    fun _ => iff_of_false Bool.false_ne_true List.not_mem_nil,by simp,by simp,Set.empty_subset _,
    isolate_fixed fixed,isolate_labels h.lower.labels h.cover.subset cl,h.lower.fees,h.lower.lasts⟩

/-! The selection certificate comes directly from the clipped forest, including all virtual tags and the correct singleton order. -/
theorem Screen.pivot
    (h : Screen (Mark.mixed m b u₀ root shape span₀) c a π p (signs γ) L (Use Q₀ S₀)
      C D z X P A₀)
    (q : Parallel P (Recover.forget (Use Q₀ S₀)))
    (h₀ : Alt D) (direct : Legal p (signs γ) (matrixForm h₀))
    (board : Flip.Encodes y₀.1 C γ) (prices : ∀ i : Fin n, y₀.2 i.val = π i)
    (names : ∀ i, u₀ i.val = (isolate L root i).val)
    (outside : ∀ i ∉ L, c.virtual i.val ≠ true)
    (fixed : ∀ i, root (root i) = root i)
    (cl : ∀ i ∈ L, root i ∈ L)
    (units : ∀ i, b.2.2 i.val.val = (e₀ i).val)
    (away : ∀ i, e₀ i ∉ L)
    (sol : Residual k₀ o (m+n) r l R S₀ e₀ p s (matrixForm h₀) Q₀ t₁.keys.fee v) :
    let x := openWave n c z y₀ u₀
    Wave.Requesting (x.attach m r b l v) false X (isolate L root) root π p γ P A₀ (matrixForm h₀)
      (Wave.chosenSet x m b v) (removed e₀ (chosen r v.2.2)) := by
  rw [forget_use] at q
  have y := h.wave h₀ direct board prices names cl outside fixed
  have ch := h.choices
  rw [← h.cover] at away ch
  have remote : ∀ i ∉ X.zone, isolate L root i = i := by
    intro i m
    exact ite_eq_right (show i ∉ L by rwa [← h.cover])
  exact y.feed remote units away sol q ch

/-! A witness for an untrimmed cabinet, its bottom tableau and the saved labels of the same state. -/
section
open Packing
variable {opt : ℕ × ℕ × Bool} {machine : Stock.Engine F k₀ δ}
  {q : Selection r} {ℓ : Layout m q n} {T₁ : Set (Fin n)}
namespace Stock

structure Traceable (R : Hubs D₀ G) (S₀ : Set G) (x₀ : Cabinet F) (c : Stock F)
    (t₁ : Palette n m) (b : Addr) (u₀ : Mem ℕ) (root : Fin n → Fin n)
    (y₀ : Tableau F) : Prop where
  branches : ∃ pieces, Stacked R x₀ pieces
  casting : ∃ shape span₀, Casts (Mark.mixed m b u₀ root shape span₀) c t₁
    (leafPrice n (c.strip x₀)) (Front.paint n x₀.1.1)
  matrix : ∃ C f, Phys.View C root (piles n x₀) (Wedge.home R) D₀.B f ∧
    Flip.Encodes y₀.1 C (columns n x₀)
  pins : ∀ i ∈ scope R S₀, savedName (piles n x₀ i) (Wedge.home R i).val 0 = (root i).val
  outside : ∀ i ∉ scope R S₀, c.virtual i.val ≠ true
  still : ∀ i ∉ scope R S₀, (piles n x₀ i).2.1 = 0
  fixed : ∀ i, root (root i) = root i
  owners : ∀ i, u₀ i.val = (isolate (scope R S₀) root i).val
  prices : ∀ i : Fin n, y₀.2 i.val = leafPrice n (c.strip x₀) i

def wave (n : ℕ) (c : Stock F) (x : Cabinet F) (y : Tableau F) (u : Mem ℕ) :=
  openWave n c (Roll.layer (c.strip x)) y u

end Stock
end

end NR53.Branched.Rescan.Period
