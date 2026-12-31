import Rank2.Forest.Attempt
import Rank2.Forest.Moves

/-! The first table uses a transfer as its scalar nonzero test. Neither
the current rank nor the gap is ever examined during this search. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Micro
open Internal Bundle Circuit Transfer Pencil Run Code Palette

variable {K J T : Type} [Field K] [DecidableEq K] {A B : Wire}
    {m d w h H v : ℕ} {g : Gauge K} {x : A K} {Z : Code A (Point d)} {z : Fin d → K}
    {P : Palette m J T K} {q : Reader A (Key m J T)} {u : Fin m → K}
    {a : Left m K} {b : Right m K} {L : Bank A Unit (Line m)} {R : Bank A (Line m) Unit}
    {Q : B K → Prop} {i j : Fin m} {hd : 15 ≤ d}

def choices : List Choice :=
  (List.finRange 15 ×ˢ List.finRange 15).map fun c i => if i = 0 then c.1 else c.2

theorem in_choices (c : Choice) : c ∈ choices := by
  refine List.mem_map.mpr ⟨(c 0,c 1),List.mem_product.mpr
    ⟨List.mem_finRange _,List.mem_finRange _⟩,?_⟩
  funext i
  fin_cases i <;> rfl

@[simp] theorem choices_length : choices.length = 225 := by
  simp [choices,List.length_product]

def observe (L : Bank A Unit (Line m)) (R : Bank A (Line m) Unit)
    (σ : Fin 2 → Fin m) : Code (Context A) Scalar :=
  Frag.times (Frag.times (Bank.pull .fst (fun i j => L i (atLine σ j))) (saved A))
    (Bank.pull .fst (fun i j => R (atLine σ i) j)) () ()

theorem observe_ok {S : Mid 2 K} (hl : Delivers g L x a w h) (hr : Delivers g R x b w h)
    (σ : Fin 2 → Fin m) (f : Bool) (hs : Small g H S) :
    Gives g (observe L R σ) (x,f,S) ((a * Palette.insert σ S * b) () ()) (readW w) (readH h H) := by
  have he := product (product ((hl.rows id (atLine σ)).before (B := Out) (f,S)) (saved_ok hs x f))
    ((hr.rows (atLine σ) id).before (B := Out) (f,S))
  simp only [Line,Fintype.card_prod,Fintype.card_fin] at he
  rw [inserted_product]
  exact (he () ()).weaken (by unfold readW; omega) (by unfold readH; omega)

def verify (hd : 15 ≤ d) (Z : Code A (Point d)) (q : Reader A (Key m J T))
    (L : Bank A Unit (Line m)) (R : Bank A (Line m) Unit) (i j : Fin m) (c : Choice) :=
  checks q (axes i j) (trial hd Z i j c) (observe L R (axes i j))

def raises (hd : 15 ≤ d) (z : Fin d → K) (C : Mid m K) (a : Left m K) (b : Right m K)
    (i j : Fin m) (c : Choice) :=
  ∃ S, Resolves C (scales (offset hd z i j c)) S ∧ a*S*b ≠ 0

def verifyW (w : ℕ) := trialW w + (readW w+5)
def verifyH (h : ℕ) := max (trialH h) (readH h (trialH h))

open scoped Classical in
theorem verify_ok (hd : 15 ≤ d) (hq : Supplies g q x P.read w h)
    (hZ : Cost g Z x z 0 h) (hw : 2 ≤ w) (hh : 2 ≤ h)
    (hl : Delivers g L x a w h) (hr : Delivers g R x b w h) (i j : Fin m) (c : Choice) :
    Meets ((verify hd Z q L R i j c).run (height g) x)
      (decide (raises hd z P.C a b i j c)) (verifyW w) (verifyH h) := by
  obtain ⟨f,hf,he⟩ := checks_ok hq (trial_ok hd hZ hw hh i j c)
    (z := fun S => (a * Palette.insert (axes i j) S * b) () ())
    (e := observe L R (axes i j)) (fun f S => observe_ok hl hr _ f) (axes i j)
  rw [ne_eq,Frag.single_zero] at he
  have heq : f = true ↔ raises hd z P.C a b i j c :=
    he.trans (small_iff (fun S => a*S*b ≠ 0))
  rwa [← Bool.eq_iff_iff.mpr (heq.trans decide_eq_true_iff.symm)]

def gain (hd : 15 ≤ d) (Z : Code A (Point d)) (q : Reader A (Key m J T))
    (L : Bank A Unit (Line m)) (R : Bank A (Line m) Unit) (i j : Fin m)
    (k : Choice → Code A B) (fallback : Code A B) :=
  Branch.pick (verify hd Z q L R i j) choices k fallback

theorem gain_runs {k : Choice → Code A B} (hd : 15 ≤ d) (fallback : Code A B)
    (hq : Supplies g q x P.read w h)
    (hZ : Cost g Z x z 0 h) (hz : Function.Injective z) (hw : 2 ≤ w) (hh : 2 ≤ h)
    (hl : Delivers g L x a w h) (hr : Delivers g R x b w h)
    (hv : ¬Vanishes a P.C b (pairMask i j) u)
    (hk : ∀ c, raises hd z P.C a b i j c → Runs g (k c) x Q v H) :
    Runs g (gain hd Z q L R i j k fallback) x Q
      (225*(verifyW w+1)+v) (max (verifyH h) H) := by
  classical
  obtain ⟨c,hc⟩ := find_witness hd hz hv
  rw [← choices_length]
  exact Branch.pick_prop (raises hd z P.C a b i j) fallback
    (fun c _ => verify_ok hd hq hZ hw hh hl hr i j c)
    ⟨c,in_choices c,hc⟩ (fun c _ => hk c)

end Rank2.Forest.Micro
