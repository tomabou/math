import Rank2.Forest.PrimalGround
import Rank2.Forest.PrimalWork

/-! Loading the entire, uncompressed instance in a basis for the
simultaneous splitting. The table construction is independent of
the input and only the table entries actually loaded are charged. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Matrix Extension Pencil Code Run Algebra

variable {n p m d k : ℕ} {K L : Type} [Field K] [Field L]

def Symbols (p d k : ℕ) (T : Fin d → Sq (Fin k) ℕ) :=
  (∀ a i j, T a i j < p) ∧
  ∀ (K L : Type) [Field K] [Field L] [CharP K p] [IsAlgClosed L] (f : K →+* L),
    ∃ (U : Sq (Fin k) L) (hU : IsUnit U.det) (z : Fin k → Fin d → L),
      (∀ i, Function.Injective (z i)) ∧
      ∀ i a, (splitting f U hU).See i (rebase (T a) K) (z i a)

theorem symbols [Fact p.Prime] (hk : k ≠ 0) (hd : d ≤ p^k) :
    ∃ T, Symbols p d k T := by
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite _
  have hn := GaloisField.finrank p hk
  let b := Module.finBasisOfFinrankEq (ZMod p) F hn
  have hc : Fintype.card (Fin d) ≤ Fintype.card F := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact hd.trans_eq (GaloisField.card p k hk).symm
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun a => coefficients b (u a),fun a i j => coefficients_lt _ _ _ _,?_⟩
  intro K L _ _ _ _ f
  let g := f.comp (ZMod.castHom (dvd_refl p) K)
  let _ : Algebra (ZMod p) L := g.toAlgebra
  let e := (Fintype.equivFinOfCardEq
    ((AlgHom.card (ZMod p) F L).trans hn)).symm
  let U := embeddingsMatrixReindex (ZMod p) L b e
  have hU : IsUnit U.det := nonsingular b e
  exact ⟨U,hU,fun i a => e i (u a),fun i => (e i).injective.comp u.injective,
    fun i a => split_see f U hU (represents b e f (u a)) i⟩

def putRect (n p k : ℕ) : Code (Rect n p) (encode (Fin k) (Rect n p)) :=
  .tab fun i => .tab fun j => ground (Fin k) (.get .arg i j)

def putData (n p m k : ℕ) : Code (Data n p m) (encode (Fin k) (Data n p m)) :=
  .pair (.seq .fst (putRect n p k)) (.pair
    (.tab fun i => .seq (.atIdx (.seq .snd .fst) i) (putRect n 2 k))
    (.tab fun i => .seq (.atIdx (.seq .snd .snd) i) (putRect 2 p k)))

def tabData (k : ℕ) (a : Data n p m K) : (encode (Fin k) (Data n p m)) K :=
  (fun i j => Matrix.scalar (Fin k) (a.1 i j),
    fun i j l => Matrix.scalar (Fin k) (a.2.1 i j l),
    fun i j l => Matrix.scalar (Fin k) (a.2.2 i j l))

def rectW (n p k : ℕ) := matCost n p (cellW k)
def dataW (n p m k : ℕ) :=
  rectW n p k + (m*(2+rectW n 2 k+2) + m*(2+rectW 2 p k+2))

theorem tabData_rel (a : Data n p m K) {f : K →+* L} {s : Spectrum (Fin k) K L}
    (hs : Ground s f) (i : Fin k) : Rel s i (Data n p m) (tabData k a) (extend f a) :=
  ⟨fun _ _ => hs _ i,fun _ _ _ => hs _ i,fun _ _ _ => hs _ i⟩

variable [DecidableEq K]

theorem putRect_eval (a : Rect n p K) :
    Eval (putRect n p k) a (fun i j => Matrix.scalar (Fin k) (a i j)) (rectW n p k) := by
  have hh : rectW n p k = matCost (Fintype.card (Fin n)) (Fintype.card (Fin p))
      (cellW (Fintype.card (Fin k))) := by simp [rectW]
  rw [hh]
  apply Eval.table
  intro i
  apply Eval.table
  intro j
  exact ground_eval ⟨rfl,le_rfl⟩

theorem putData_eval (a : Data n p m K) :
    Eval (putData n p m k) a (tabData k a) (dataW n p m k) := by
  have h₁ : Eval (.fst : Code (Data n p m) _) a a.1 0 := ⟨rfl,le_rfl⟩
  have h₂ (i : Fin m) : Eval (.atIdx (.seq .snd .fst) i : Code (Data n p m) _) a
      (a.2.1 i) 2 := ⟨rfl,le_rfl⟩
  have h₃ (i : Fin m) : Eval (.atIdx (.seq .snd .snd) i : Code (Data n p m) _) a
      (a.2.2 i) 2 := ⟨rfl,le_rfl⟩
  have he := (h₁.seq (putRect_eval (k := k) a.1)).pair
    ((Eval.table fun i => (h₂ i).seq (putRect_eval (k := k) _)).pair
      (Eval.table fun i => (h₃ i).seq (putRect_eval (k := k) _)))
  rw [Fintype.card_fin,zero_add] at he
  exact he

variable (T : Fin d → Sq (Fin k) ℕ) (ht : ∀ a i j, T a i j < d)

def load (ht : ∀ a i j, T a i j < d) (n p m : ℕ) :
    Code (Ask d n p m) (Both (Cell k) (encode (Fin k) (Ask d n p m))) :=
  .pair (numeral (Fin k) true) (.pair (.seq .fst (putSymbols T ht))
    (.seq .snd (putData n p m k)))

def loadW (d n p m k : ℕ) := cellW k + (d * (cellW k + 2) + dataW n p m k)

theorem load_eval (a : Data n p m K) :
    Eval (load T ht n p m) (residues d K,a)
      ((1 : Sq (Fin k) K), (fun i => rebase (T i) K),tabData k a)
      (loadW d n p m k) := by
  have h : Eval (numeral (Fin k) true : Code (Ask d n p m) _) (residues d K,a)
      (1 : Sq (Fin k) K) (cellW (Fintype.card (Fin k))) := by
    apply Eval.table
    intro i
    apply Eval.table
    intro j
    simp [Eval,exec,Code.run,Run.step,Matrix.one_apply]
  have h₁ : Eval (.fst : Code (Ask d n p m) _) (residues d K,a) (residues d K) 0 :=
    ⟨rfl,le_rfl⟩
  have h₂ : Eval (.snd : Code (Ask d n p m) _) (residues d K,a) a 0 :=
    ⟨rfl,le_rfl⟩
  have he := h.pair ((h₁.seq (symbols_eval T ht)).pair (h₂.seq (putData_eval (k := k) a)))
  rw [Fintype.card_fin,zero_add,zero_add] at he
  exact he

end Rank2.Primal

