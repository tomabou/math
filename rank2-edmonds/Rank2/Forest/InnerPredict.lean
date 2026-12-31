import Rank2.Forest.InnerMove
import Rank2.Forest.Forecast
import Rank2.Forest.Decision

/-! Preparing a compressed connected instance from its principal
table and a single terminal column. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Inner
open Internal Circuit Forecast PredictionCode Code Run Polynomial

abbrev FullTree (k : ℕ) := Tree (Support.all k)
abbrev Row (k : ℕ) := Mat Unit (Line k)
abbrev Feed (d k : ℕ) := Both (Point d) (Data k)

variable {k d h w b₀ : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {C : Mid k K} {b : Right k K} {z : Fin d → K} {P : ℕ[X]}
    {T : FullTree k}

def core (k : ℕ) := Code.get (.fst : Code (Data k) (Mat (Line k) (Line k)))
def col (k : ℕ) := Code.get (.snd : Code (Data k) (Mat (Line k) Unit))

theorem core_ok (hC : Small g h C) (b : Right k K) : Delivers g (core k) (C,b) C 4 h :=
  Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ hC

theorem col_ok (C : Mid k K) (hb : Small g h b) : Delivers g (col k) (C,b) b 4 h :=
  Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ hb

def predicted (T : FullTree k) : Code (Data k) (Row k) :=
  .keep (create T.parent (core k) (col k))
    (.matrix fun _ i => .atIdx (.atIdx .snd i.1) i.2)

def predictW (k : ℕ) := Forecast.cost k 4 + matCost 1 (k*2) 4

theorem predict_ok (hC : Small g h C) (hb : Small g h b) (T : FullTree k) :
    Cost g (predicted T) (C,b) (T.predicted C b) (predictW k) (high k h) := by
  have he := created T.parent (core_ok hC b) (col_ok C hb) (by decide)
  let y := measured T.parent C b (levels k)
  have hy : Cost g (.snd : Code (Both (Data k) (Rows k)) _) ((C,b),y) y 0 (high k h) :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,he.low⟩
  have hf : Cost g (.matrix fun _ i => .atIdx (.atIdx .snd i.1) i.2 :
      Code (Both (Data k) (Rows k)) (Row k)) ((C,b),y) (T.predicted C b)
      (matCost 1 (k*2) 4) (high k h) := by
    rw [show 1 = Fintype.card Unit from Fintype.card_unit.symm,
      show k*2 = Fintype.card (Line k) by simp [Line]]
    apply Cost.matrix
    rintro ⟨⟩ i
    have hr := (hy.get i.1).get i.2
    unfold y at hr
    rw [measured_eq (T := T) (fun j _ => rfl) (levels_bound k) (by rfl)] at hr
    exact hr
  exact (he.keep hf).weaken le_rfl (by omega)

def feed (d : ℕ) (T : FullTree k) : Code (Feed d k) (Internal.Input d k) :=
  .pair .fst (.pair (.tab fun i => .addr (T.parent i)) (.pair (.seq .snd (predicted T)) .snd))

def feedW (k : ℕ) := k*3+predictW k

theorem feed_ok (hC : Small g h C) (hb : Small g h b) (z : Fin d → K) (T : FullTree k) :
    Meets ((feed d T).run (height g) (z,C,b)) (z,T.parent,T.predicted C b,C,b)
      (feedW k) (high k h) := by
  have ha : Meets ((Code.fst (A := Point d) (B := Data k)).run (height g) (z,C,b)) z 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hd : Meets ((Code.snd (A := Point d) (B := Data k)).run (height g) (z,C,b))
      (C,b) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht := Cost.table (fun i => Cost.addr (A := Feed d k) g (z,C,b) (T.parent i))
  rw [Fintype.card_fin] at ht
  exact (pair_meets ha (pair_meets ht.run (pair_meets
    (seq_meets hd (predict_ok hC hb T).run) hd))).weaken (by unfold feedW; omega) (by omega)

theorem queried {q : Decision.Solver d k} (hq : Decision.Correct q w P)
    (hz : Stage.Alphabet g b₀ z) (hC : Small g h C) (hb : Small g h b)
    (hs : Bridge.Safe T C b) :
    ∃ e, Meets (((feed d T).seq q).run (height g) (z,C,b)) e
      (feedW k+w) (high k h + P.eval (b₀+high k h+d+k)) ∧
      (e = false ↔ Vanishes (T.predicted C b) C b (Support.all k) 0) := by
  have hh : h ≤ high k h := by unfold high; omega
  obtain ⟨e,he,hv⟩ := hq K g b₀ (high k h) z T _ _ _ hz (predict_ok hC hb T).low
    (fun i j => (hC i j).trans hh) (fun i j => (hb i j).trans hh) rfl hs
  exact ⟨e,(seq_meets (feed_ok hC hb z T) he).weaken le_rfl (by omega),hv⟩

theorem answered {q : Internal.Solver d k} (hq : Internal.Correct q w P)
    (hz : Stage.Alphabet g b₀ z) (hC : Small g h C) (hb : Small g h b)
    (hs : Bridge.Safe T C b)
    (hn : ¬ Vanishes (T.predicted C b) C b (Support.all k) 0) :
    ∃ x, Meets (((feed d T).seq q).run (height g) (z,C,b)) (true,x)
      (feedW k+w) (high k h + P.eval (b₀+high k h+d+k)) ∧
      Stage.Bounded g (4*b₀+20) x ∧ Bridge.Answer T C b x := by
  have hh : h ≤ high k h := by unfold high; omega
  obtain ⟨e,x,he,hx,hv⟩ := hq K g b₀ (high k h) z T _ _ _ hz (predict_ok hC hb T).low
    (fun i j => (hC i j).trans hh) (fun i j => (hb i j).trans hh) rfl hs
  rcases hv with ⟨_,hv⟩|⟨rfl,hv⟩
  · exact (hn hv).elim
  exact ⟨x,(seq_meets (feed_ok hC hb z T) he).weaken le_rfl (by omega),hx,hv⟩

end Rank2.Forest.Inner
