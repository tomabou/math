import Rank2.Large.Seal

/-! A detected sample gives one row and a small basis of right
columns. Preserving nonvanishing there suffices for the full test. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Contact
open Matrix Finset Transfer Pencil Run Code Polynomial Scheme

variable {m M d n w H G b h r : ℕ} {P : ℕ[X]} {K I J : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] {L : Matrix I (Line m) K} {R : Matrix (Line m) J K}
  {Y C D : Matrix (Line m) (Line m) K} {z : Fin d → K} {g : Gauge K}
  {x : Line m → Fin m → K} {B : Finset J} {y : Fin m → K}

omit [DecidableEq K] [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] in
theorem reduce {i : I} {j : Line m} (hs : Reach.Samples C (pick R B) Y x)
    (hn : (L*Y) i j ≠ 0) :
    Good (Review.oneRow L i) C C (pick R B) (x j) := by
  obtain ⟨hr,hx⟩ := hs j
  refine ⟨hr,hr,fun he => hn ?_⟩
  change (L*Y).col j i = 0
  rw [Matrix.col_mul_eq_mulVec_col]
  rcases hx with he'|⟨v,hv⟩
  · rw [he',Matrix.mulVec_zero]; rfl
  · rw [hv,← Matrix.col_mul_eq_mulVec_col,← Matrix.mul_assoc]
    exact congrFun (congrFun he ()) v

omit [DecidableEq K] [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] in
theorem Good.lift {i : I} (h : Good (Review.oneRow L i) C D (pick R B) y) :
    Good L C D R y := by
  refine ⟨h.first,h.second,fun he => h.nonzero ?_⟩
  ext _ j
  exact congrFun (congrFun he i) j.val

abbrev Task (d m : ℕ) (I J : Type) :=
  Both (Review.Task d m I J) (Mat (Line m) (Line m))

abbrev Tested (d m : ℕ) (I J : Type) :=
  Both (Task d m I J) (Tester.Sample m)

def single (k : Scheme n w H G) (u : Aligner d M r P) (B : Finset J)
    (i : I) (j : Line m) : Code (Tested d m I J) (Point m) :=
  let L : Code (Tested d m I J) _ := Code.seq .fst (.seq .fst .fst)
  let W : Code (Tested d m I J) _ := Code.seq .fst (.seq .fst .snd)
  let l := L.seq (getRows (fun _ : Unit => i) id)
  let r := (W.seq (.seq .snd .snd)).seq (getRows id ((↑) : B → J))
  let c := W.seq (.seq .snd .fst)
  let d₀ := Code.seq (.fst : Code (Tested d m I J) _) .snd
  let t := Code.atIdx (Code.seq (.snd : Code (Tested d m I J) _) .snd) j
  (Code.pair (W.seq .fst) (build k l c d₀ r t)).seq (u.merge m)

def peak (P : ℕ[X]) (b n H G h : ℕ) :=
  roof n H G h 49 + P.eval (b + roof n H G h 49 + n + 3)

set_option maxHeartbeats 600000 in
omit [Online.Address I] in
theorem single_ok (k : Scheme n w H G) (u : Aligner d M r P) (hz : Stage.Alphabet g b z)
    (hl : Small g h L) (hc : Small g h C) (hd : Small g h D) (hr : Small g h R)
    (hx : Tester.Result g h C R B Y x) (hb : 2 ≤ h) (hm : m ≤ M) (hn : m*2 ≤ n)
    {i : I} {j : Line m} (hh : (L*Y) i j ≠ 0) :
    ∃ y, Good L C D R y ∧ (∀ i, y i ∈ Set.range z) ∧
      Meets ((single k u B i j).run (height g) (((L,z,C,R),D),Y,x)) y
        (prepWork n w+r) (peak P b n H G h) := by
  let s : Tested d m I J K := (((L,z,C,R),D),Y,x)
  let W : Code (Tested d m I J) _ := Code.seq .fst (.seq .fst .snd)
  have h₀ : Meets ((W.seq .fst).run (height g) s) z 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Reads g (Code.seq .fst (.seq .fst .fst)) s L 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Reads g (W.seq (.seq .snd .fst)) s C 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₃ : Reads g (Code.seq .fst .snd) s D 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₄ : Reads g (W.seq (.seq .snd .snd)) s R 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₅ : Meets ((Code.atIdx (.seq .snd .snd) j : Code (Tested d m I J) _).run
      (height g) s) (x j) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hI := Fintype.card_unit.le.trans k.pos
  have hJ := hx.card.trans hn
  have hM := (line_size _).le.trans hn
  have hL := (Done.start k h₁ hl).take (f := fun _ : Unit => i) (q := id) hI hM
  have hR := (Done.start k h₄ hr).take (f := id) (q := ((↑) : B → J)) hM hJ
  have he := reduce hx.samples hh
  obtain ⟨A,ha,hg,hw⟩ := build_ok hL (Done.start k h₂ hc) (Done.start k h₃ hd) hR
    h₅ (hx.bounded j) hb hI hJ hM (of_regular he.first) he.nonzero
  obtain ⟨y,hy,hy',hy''⟩ := u.valid m hm K g b _ z A hz ha
  have hmn : m ≤ n := by omega
  have hp := eval_mono P (Nat.add_le_add_right (Nat.add_le_add_left hmn
    (b + roof n H G h 49)) 3)
  dsimp only at hp
  exact ⟨y,(hg _ hy'').lift,hy',(seq_meets (pair_meets h₀ hw) hy).weaken
    (by omega) (by unfold peak; omega)⟩

end Rank2.Large.Contact
