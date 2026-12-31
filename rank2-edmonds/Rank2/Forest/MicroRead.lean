import Rank2.Forest.Micro

/-! On any one proposed two-site move, every entry of the translated
table can be tested with a constant number of scalar accesses. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Micro
open Internal Bundle Circuit Transfer Pencil Run Code Palette

variable {K J T : Type} [Field K] [DecidableEq K] {S : Mid 2 K} {u : Fin 2 → K}
    {A : Wire} {m w h n H : ℕ} {g : Gauge K} {x : A K}
    {P : Palette m J T K} {q : Reader A (Key m J T)} {σ : Fin 2 → Fin m}
    {t : Fin 2 → Code A Scalar} {f : Bool}

abbrev Context (A : Wire) := Both A Out

def tall (q : Reader A (Key m J T)) (σ : Fin 2 → Fin m) :
    Bank A (Line m) (Line 2) := fun i j => q (.core i (atLine σ j))

def wide (q : Reader A (Key m J T)) (σ : Fin 2 → Fin m) :
    Bank A (Line 2) (East m J) := fun i =>
  _root_.Sum.elim (fun j => q (.core (atLine σ i) j)) (fun j => q (.terminal (atLine σ i) j))

def saved (A : Wire) : Bank (Context A) (Line 2) (Line 2) :=
  Code.get (.seq .snd .snd)

theorem product {I R : Type} {a : Bank A I (Line 2)} {b : Bank A (Line 2) R}
    {M : Matrix I (Line 2) K} {P : Matrix (Line 2) R K} {v t : ℕ}
    (ha : Delivers g a x M w h) (hb : Delivers g b x P v t) :
    Delivers g (Frag.times a b) x (M*P)
      (Fintype.card (Line 2)*(w+(v+1)+1)+1)
      (Fintype.card (Line 2)*(h+t+2+3)+2) := by
  intro i k
  have hl : (Merge.Formula.indices (Line 2)).length = Fintype.card (Line 2) := by
    rw [Merge.Formula.indices,List.length_ofFn]
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (Online.Numbered.code (I:=Line 2)).symm
  rw [Matrix.mul_apply]
  simpa only [Frag.times,Merge.Formula.total,hl] using
    Gives.sumList (fun j => (ha i j).mul (hb j k)) (Merge.Formula.indices (Line 2))

def correction (q : Reader A (Key m J T)) (σ : Fin 2 → Fin m) :=
  Frag.times (Frag.times (Bank.pull .fst (tall q σ)) (saved A)) (Bank.pull .fst (wide q σ))

def read (q : Reader A (Key m J T)) (σ : Fin 2 → Fin m) :
    Reader (Context A) (Key m J T)
  | .core i j => .add (.seq .fst (q (.core i j))) (correction q σ i (.inl j))
  | .terminal i j => .add (.seq .fst (q (.terminal i j))) (correction q σ i (.inr j))
  | .frozen i => .seq .fst (q (.frozen i))

def readW (w : ℕ) := 21*w+115
def readH (h H : ℕ) := 21*h + 16*H + 113

theorem saved_ok (hs : Small g H S) (x : A K) (f : Bool) :
    Delivers g (saved A) (x,f,S) S 4 H :=
  Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ hs

theorem read_ok (hq : Supplies g q x P.read w h) (hs : Small g H S)
    (σ : Fin 2 → Fin m) (f : Bool) :
    Supplies g (read q σ) (x,f,S) (P.moved (Palette.insert σ S)).read (readW w) (readH h H) := by
  have ht : Delivers g (tall q σ) x (P.leftStrip σ) w h := fun i j => hq _
  have hv : Delivers g (wide q σ) x (P.rightStrip σ) w h := by
    rintro i (j|j) <;> exact hq _
  have hu := product (product (ht.before (B := Out) (f,S)) (saved_ok hs x f)) (hv.before (B := Out) (f,S))
  simp only [Line,Fintype.card_prod,Fintype.card_fin] at hu
  have he (k : Key m J T) : Gives g (.seq .fst (q k) : Code (Context A) Scalar) (x,f,S) (P.read k) w h := by
    have hp : Meets ((Code.fst (B := Out)).run (height g) (x,f,S)) x 0 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    exact (Gives.seq hp (hq k)).weaken (by omega) (by omega)
  rintro (⟨i,j⟩|⟨i,j⟩|i)
  · rw [read_moved_core]
    exact ((he (.core i j)).add (hu i (.inl j))).weaken (by unfold readW; omega)
      (by unfold readH; omega)
  · rw [read_moved_terminal]
    exact ((he (.terminal i j)).add (hu i (.inr j))).weaken (by unfold readW; omega)
      (by unfold readH; omega)
  · exact (he (.frozen i)).weaken (by unfold readW; omega) (by unfold readH; omega)

def checks (q : Reader A (Key m J T)) (σ : Fin 2 → Fin m)
    (t : Fin 2 → Code A Scalar) (e : Code (Context A) Scalar) : Code A Flag :=
  .keep (sample q σ t) (Frag.both (.seq .snd .fst) (Branch.nz e))

theorem checks_ok (hq : Supplies g q x P.read w h)
    (ht : ∀ i, Gives g (t i) x (u i) w h)
    {e : Code (Context A) Scalar} {z : Mid 2 K → K}
    (he : ∀ (f : Bool) (S : Mid 2 K), Small g (trialH h) S → Gives g e (x,f,S) (z S) n H)
    (σ : Fin 2 → Fin m) :
    ∃ a : Bool, Meets ((checks q σ t e).run (height g) x) a
      (trialW w+(n+5)) (max (trialH h) H) ∧
        (a = true ↔ regular (subB σ P.C) (scales u) ∧ z (res (subB σ P.C) (scales u)) ≠ 0) := by
  obtain ⟨f,hf,hv⟩ := sample_ok hq ht σ
  let U := res (subB σ P.C) (scales u)
  have hs : Small g (trialH h) U := hf.low.2
  have hb : Cost g (.seq .snd .fst : Code (Context A) Flag) (x,f,U) f 0 0 :=
    ⟨⟨rfl,le_rfl,le_rfl⟩,trivial⟩
  have hc : Cost g (Branch.nz e) (x,f,U) (decide (z U ≠ 0)) (n+3) H :=
    ⟨Branch.nz_meets (he f U hs),trivial⟩
  exact ⟨_,(keep_meets hf.run (hb.conjunction hc).run).weaken (by omega) (by omega),
    by simp [hv,U]⟩

end Rank2.Forest.Micro
