import NR53.OrioleOriginStart
import NR53.InitLabPeriodPointer

/-! Reading the name at depth zero identifies exactly one entire fibre of the original pair partition, even if its chosen pivot has changed. -/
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

section
variable {x₀ : Cabinet F} {ρ : Fin n → Fin n}
namespace Bottom

theorem class_at (h : Phys.Tree C root u j L f) (v : i ∈ L) :
    ∃ b ∈ L, root b = root i ∧ ∀ k, root k = root i →
      k ∈ L ∧ savedName (u k) j.val 0 = b.val := by
  induction h with
  | @leaf u j L _ e pair base _ _ =>
    have y := (pair i).mp v
    refine ⟨j,e,y.symm,?_⟩
    intro k h
    have q := (pair _).mpr (h.trans y)
    exact ⟨q,by rw [savedName,base _ q,ite_eq_left rfl]⟩
  | @node u j L _ _ B _ top sub pt _ _ _ ih =>
    have d := top i v
    obtain ⟨b,k,r,z⟩ := ih _ d rfl
    refine ⟨b,sub _ d k,r,?_⟩
    intro l y
    obtain ⟨h,a⟩ := z l y
    have e := sub _ d h
    exact ⟨e,(bottom_before pt e h).trans a⟩

def pin (u : Fin n → Pile F) (a : Fin n → Fin n) (i : Fin n) :=
  if h : savedName (u i) (a i).val 0 < n then
    (⟨savedName (u i) (a i).val 0,h⟩ : Fin n)
  else i

theorem read (h : Phys.View C root u a D f) (i : Fin n) :
    savedName (u i) (a i).val 0 = (pin u a i).val ∧
    root (pin u a i) = root i ∧ ∀ k, root k = root i → pin u a k = pin u a i := by
  obtain ⟨b,_,e,j⟩ := class_at (h.here i) (i:=i) rfl
  have m (k) (q : root k = root i) : pin u a k = b := by
    have c := (j k q).2
    rw [← h.covers k i q] at c
    exact Fin.ext (by rw [pin,dite_eq_left (show savedName (u k) (a k).val 0 < n from
      c.trans_lt b.isLt)]; exact c)
  rw [m i rfl]
  exact ⟨(j _ rfl).2,e,m⟩

/-! Replace mathematical pair names by the pins read from the tape without changing the represented alternating form. -/
theorem rekey_tree (h : Phys.Tree C root u j L f)
    (v : ∀ i j, ρ i = ρ j ↔ root i = root j) :
    Phys.Tree C ρ u j L f := by
  induction h with
  | leaf e p b z g => exact .leaf e (fun i => (p i).trans (v _ _).symm) b z g
  | node e ch sub pt _ x y ih => exact .node e ch sub pt ih x y

theorem fibre (h : Phys.View C root u a D f) (i j : Fin n) :
    pin u a i = pin u a j ↔ root i = root j := by
  refine ⟨fun b => ?_,(read h j).2.2 i⟩
  exact (read h i).2.1.symm.trans ((congrArg root b).trans (read h j).2.1)

theorem view (h : Phys.View C root u a D f) :
    Phys.View C (pin u a) u a D f :=
  ⟨h.fixed,fun j v => rekey_tree (h.trees j v) (fibre h),h.cross⟩

theorem fixed (h : Phys.View C root u a D f) (i : Fin n) :
    pin u a (pin u a i) = pin u a i :=
  (fibre h _ _).mpr (read h i).2.1

end Bottom
end

/-! Compute the upper solver's owners by one scalar test at the hub and a single read of the saved name on each working axis. -/
section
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
open Packing
variable {opt : ℕ × ℕ × Bool} {machine : Stock.Engine F k₀ δ}
  {q : Selection r} {ℓ : Layout m q n} {T₁ : Set (Fin n)}
open NR53.Interval
variable {N₀ K₀ : ℕ} {E₀ E₁ Z : Selection m} {a₀ : Stock.Launch F}
open Rack
variable {B₀ : ℕ} {Ω : Form F (Fin n → F)}
variable {A₂ : Mat F r m} {cost : Fin m → ℤ} {D₂ : Prices r e}
variable {z₀ : Depot F} {P₀ : G → FamilyOut F (Fin n)}
  {g₁ : ↥(chosen r l.2) → Fin n}
  {τ : Reprice.Task (Ordinary.Name m (chosen r l.2)) n}
  {S₁ T₂ : Selection r} {J₁ J₂ : Selection m}
  {f₁ : ↥S₁ → Fin n} {d₁ : IndexStack F}
open scoped symmDiff

namespace Bottom

def names (x : Cabinet F) :=
  let d := x.1.1.1.1
  tab 0 d.1.1 (fun i => if d.2.2.2 (d.2.1 i) = 0 then pointed x i 0 else i)

theorem paid_names (t : I → Cabinet F) (h : Budget T₀)
    (m : ∀ i, ((t i).1.1.1.1.1.1:ℝ) ≤ T₀ i) :
    Paid F t (fun i => names (t i)) T₀ := by
  have x := Fixed.var (F:=F) (X:=Cabinet F)
  have k := Fixed.var (F:=F) (X:=Cabinet F × ℕ)
  have d := k.fst.fst.fst.fst.fst
  have u := d.snd.fst.get k.snd
  have y := k.fst.snd.get k.snd
  have p := ((Fixed.num 0).eq y.snd.fst).by_test u (y.snd.snd.get (.num 0)).snd.fst
  exact x.fst.fst.fst.fst.fst.fst.payTab (.num 0)
    ((d.snd.snd.snd.get u).isZero.by_test p k.snd) _ h m

theorem name_spec
    (ok : InputOK R x₀.1.1.1.1)
    (g : AllGates D₀ g₀) (v : Phys.View C root (piles n x₀) (Wedge.home R) D₀.B f)
    (i : Fin n) :
    names x₀ i.val =
      (isolate (Stock.scope R (others R g₀)) (pin (piles n x₀) (Wedge.home R)) i).val := by
  simp only [names,ok.length,tab_in _ _ i.isLt,ok.hub,ok.input]
  by_cases b : g₀ (R.hub (R.ofAxis i))
  · have d : i ∉ Stock.scope R (others R g₀) := fun z => z b
    rw [g.onGate _ b,ite_eq_right one_ne_zero,isolate,ite_eq_right d]
  have d : i ∈ Stock.scope R (others R g₀) := b
  rw [g.offGate _ b,ite_eq_left rfl,isolate,ite_eq_left d,pointed,ok.hub]
  exact (read v i).1

end Bottom

/-! Only a virtual tag uses its owner's address. The physical singleton split does not alter the cast on any tagged cut. -/
namespace Mark

theorem Cuts.scoped (q₁ : Cuts root T₁ π s shape span₀) (h : Plain ℓ T₁ π s)
    (f₀ : Names ℓ b) (o₀ : ∀ i, u₀ i.val = (isolate L root i).val)
    (v₀ : ∀ i : Fin n, c.virtual i.val = true ↔ i ∈ T₁)
    (g : T₁ ⊆ L) :
    Casts (mixed m b u₀ root shape span₀) c (color ℓ root T₁ π) π s := by
  refine ⟨fun i k t g => (color_spec.mp t).1 ((v₀ i).mp g),
    fun _ _ t => exposure f₀ t,fun _ _ t _ => (color_spec.mp t).actual q₁.closed h,
    ?_,?_,fun i u => q₁.shapeAt i ((v₀ _).mp u),
    fun j u => q₁.side j ((v₀ _).mp u)⟩
  · intro i
    exact Bool.eq_iff_iff.mpr ((v₀ i).trans ((q₁.closed i).trans (v₀ _).symm))
  intro i u
  have y := place_virtual (m:=m) (d:=b) o₀ i
  rw [isolate,ite_eq_left (g ((v₀ i).mp u))] at y
  exact y

end Mark

end

end NR53.Branched.Rescan.Period
