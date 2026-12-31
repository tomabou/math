import Rank2.Reach.Regular

/-! Computing one sampled transfer column. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix Unit (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) Unit K} {x y : Fin m → K}
local notation "T" => Line m
open Internal
open Code Elim
variable {G b h n p t r v : ℕ} [DecidableEq K] {g : Gauge K}
  {z : Fin d → K} {P Q : ℕ[X]}

abbrev SolveC (m : ℕ) := Solve (Line m) (Line m)
abbrev Col (m : ℕ) := Mat (Line m) Unit
abbrev SampleIn (m : ℕ) := Both (Both (LMat m) (Col m)) (Point m)
abbrev Sample (m : ℕ) := Both (Point m) (Col m)

def sample (e : SolveC m) : Code (SampleIn m) (Col m) :=
  let c : Code (SampleIn m) (LMat m) := .seq .fst .fst
  let d : Code (SampleIn m) (Col m) := .seq .fst .snd
  let u : Code (SampleIn m) (LMat m) := .seq .snd (diag m)
  let M := Code.call .minusM (Merge.ident T _) (times c u)
  times u (times ((M.seq e).seq .snd) d)

def sampleH (m G h : ℕ) :=
  dotH m (h+2) (dotH m (pivotH m G (2+dotH m h (h+2)+3)) h)

theorem sample_ok {e : SolveC m} (hw : Big m w)
    (he : Gauss e w (4*dim m) (G*(4*dim m))) (hb : Small g h B) (hd : Small g h D)
    (hx : Stage.Bounded g h x) (hr : regular B (scales x)) :
    Cost g (sample e) ((B,D),x) (res B (scales x) * D) (8*w) (sampleH m G h) := by
  let a : SampleIn m K := ((B,D),x)
  have hc : Cost g (.seq .fst .fst : Code (SampleIn m) _) a B 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hb⟩
  have h₁ : Cost g (.seq .fst .snd : Code (SampleIn m) _) a D 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hd⟩
  have hu : Cost g (.seq .snd (diag m) : Code (SampleIn m) _) a (scales x) w (h+2) :=
    ((Cost.snd (A:=Both (LMat m) (Col m)) (B:=Point m) (g:=g) (h:=h) (B,D) hx).seq
      (diag_ok hw hx)).weaken (by omega) (by omega)
  have ht := size_line m
  have hi := Merge.identity (I:=T) (A:=SampleIn m) g a
  have hm := hi.matSub (times_ok hw ht ht ht hc hu)
  have hp := Merge.inverse hm he ht hr
  have hy := times_ok hw ht ht (size_unit m) hu (times_ok hw ht ht (size_unit m) hp h₁)
  rw [res,Matrix.mul_assoc]
  refine hy.weaken ?_ le_rfl
  unfold Cost.plusW
  have := area hw ht ht (le_refl 9)
  have := area hw ht ht (by decide : 1 ≤ 9)
  omega

structure Tools (d m : ℕ) where
  search : Core d m
  piv : PivotCode m
  align : Align m d
  solve : SolveC m

structure Fits (p : Tools d m) (w G : ℕ) (P Q : ℕ[X]) : Prop where
  size : Big m w
  search : Stage.Achieves p.search 2 0 w P
  piv : Gauss p.piv w (4*dim m) (G*(4*dim m))
  align : Merge.Aligns p.align w Q
  solve : Gauss p.solve w (4*dim m) (G*(4*dim m))

variable {kit : Tools d m}

def candidate (kit : Tools d m) : Code (Ask d m) (Sample m) :=
  (resolve kit.search kit.piv kit.align).keep
    (.pair .snd (.seq (.pair (.seq (.seq .fst .snd) .snd) .snd) (sample kit.solve)))

def candidateH (P Q : ℕ[X]) (d m G h : ℕ) := resolveH P Q d m G h + h + sampleH m G h

theorem Fits.candidate (hk : Fits kit w G P Q)
    (hz : Stage.Alphabet g h z) (ha : Low g h (Triple m) (A,B,D)) :
    ∃ y, Cost g (candidate kit) (z,A,B,D) (y,res B (scales y) * D) (42*w)
      (candidateH P Q d m G h) ∧ (∀ i, y i ∈ Set.range z) ∧ regular B (scales y) ∧
        Stage.Close (pack A B D) (Support.all m) y 0 := by
  obtain ⟨y,hy,hs,hr,ht⟩ := resolve_ok hk.size hk.search hk.piv hk.align hz ha
  have hb : Stage.Bounded g h y := by
    intro i
    obtain ⟨j,hj⟩ := hs i
    rw [← hj]; exact hz.2 j
  have hc : Cost g (.seq (.seq .fst .snd) .snd : Code (Both (Ask d m) (Point m)) _)
      ((z,A,B,D),y) (B,D) 0 h := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha.2⟩
  have hf := Cost.snd (A:=Ask d m) (B:=Point m) (g:=g) (h:=h) (z,A,B,D) hb
  have hv := sample_ok hk.size hk.solve (D:=D) ha.2.1 ha.2.2 hb hr
  exact ⟨y,(hy.keep (hf.pair ((hc.pair hf).seq hv))).weaken (by have := large hk.size; omega)
    (by unfold candidateH; omega),hs,hr,ht⟩

end Rank2.Reach
