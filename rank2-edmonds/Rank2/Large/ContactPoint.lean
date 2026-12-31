import Rank2.Large.Order
import Rank2.Large.ContactSample

/-! Given that the transfer is not identically zero, find a point
over the original alphabet meeting both denominator conditions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Contact
open Matrix Finset Transfer Pencil Run Code Polynomial Scheme

variable {m M d n w H G b h r f N s t : ℕ} {P Q : ℕ[X]} {K I J : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq J] {L : Matrix I (Line m) K} {R : Matrix (Line m) J K}
  {C D : Matrix (Line m) (Line m) K} {z : Fin d → K} {g : Gauge K}

def post (k : Scheme n w H G) (u : Aligner d s w P) (B : Finset J) :
    Option (I × Line m) → Code (Tested d m I J) (Point m)
  | none => .tab fun _ => .lit false
  | some (i,j) => single k u B i j

def locate (k : Scheme n w H G) (u : Aligner d s w P) (q : Tester d M r Q) :
    Code (Task d m I J) (Point m) :=
  ((q.find.pre (.seq .fst .snd)).keep).route fun B =>
    (Detect.scanAll (.seq .fst (.seq .fst .fst)) (.seq .snd .fst)).route (post k u B)

def work (s n w r f N : ℕ) :=
  Tester.cost r s N + Detect.cost f s s + (prepWork n w+w)

def high (P Q : ℕ[X]) (d b h s n H G N : ℕ) :=
  let v := Tester.peak Q d b h s N
  v + Detect.peak s h v + peak P b n H G (v+h+2)

set_option maxHeartbeats 500000 in

theorem locate_ok (k : Scheme n w H G) (u : Aligner d s w P) (q : Tester d M r Q)
    (hz : Stage.Alphabet g b z)
    (hl : Small g h L) (hc : Small g h C) (hd : Small g h D) (hr : Small g h R)
    (hm : m ≤ M) (hs : m*2 ≤ s) (hn : s ≤ n) (hN : s ≤ N)
    (hi : Fintype.card I ≤ f) (hj : Fintype.card J ≤ N)
    (hfail : ¬ Reach.Silent L C R) :
    ∃ y, Good L C D R y ∧ (∀ i, y i ∈ Set.range z) ∧
      Meets ((locate k u q).run (height g) ((L,z,C,R),D)) y
        (work s n w r f N) (high P Q d b h s n H G N) := by
  obtain ⟨B,Y,x,hY,h₀⟩ := q.find_ok hz hm hc hr hs hN hj
  let S : Tested d m I J K := (((L,z,C,R),D),Y,x)
  have h₁ : Meets ((Code.seq .fst .snd : Code (Task d m I J) _).run (height g)
      ((L,z,C,R),D)) (z,C,R) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Reads g (Code.seq .fst (.seq .fst .fst)) S L 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₃ : Reads g (Code.seq .snd .fst) S Y 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hu : L * Y ≠ 0 := fun he => hfail ((hY.test _ _).mp he)
  have hL := (line_size m).le.trans hs
  obtain ⟨i,j,hnz,h₄⟩ := Detect.scan_present h₂ h₃ hl hY.small hi hL hL hu
  let v := Tester.peak Q d b h s N
  have hh : h ≤ v+h+2 := by omega
  have hb : v ≤ v+h+2 := by omega
  have hX : Tester.Result g (v+h+2) C R B Y x :=
    ⟨hY.span,hY.card,hY.small.mono hb,fun i => (hY.bounded i).mono hb,hY.test,hY.samples⟩
  obtain ⟨y,hy,hz',h₅⟩ := single_ok k u hz (hl.mono hh) (hc.mono hh) (hd.mono hh)
    (hr.mono hh) hX (by omega) (by omega) (hs.trans hn) hnz
  have h₆ := h₄.route (f := post k u B) h₅
  have hw := ((h₀.pre h₁).keep).route
    (f := fun B => (Detect.scanAll (.seq .fst (.seq .fst .fst))
      (.seq .snd .fst)).route (post k u B)) h₆
  exact ⟨y,hy,hz',hw.weaken (by unfold work; omega)
    (by dsimp only [high]; unfold v at *; omega)⟩

end Rank2.Large.Contact
