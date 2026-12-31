import Rank2.UniformExtension.Launch
import Rank2.Extension.Synthesis

/-! Compatibility with the compressed-procedure interface. A *single*
translated program Q per P suffices for every small characteristic:
only the generated alphabet depends on the scan. This lemma takes P
as a supplied Code object. It does not charge the synthesis of P or
the traversal of its whole syntax to form Q. Generation of the gate
library and of the alphabet, and all selected execution costs, are
accounted for separately below. -/
set_option autoImplicit false
namespace Rank2.UniformExtension
open Extension Run
variable {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    {d m n c : ℕ}

abbrev Side (d m n : ℕ) :=
  Code (Both (encode (Fin n) (Point d)) (Buf m)) (Reply m)

def core (n m d : ℕ) :
    Code (Both (encode (Fin n) (Point d)) (Buf m))
      (Both (Extension.Block (Fin n)) (encode (Fin n) (Request d m))) :=
  .pair (Extension.numeral (Fin n) true) (.pair .fst (.seq .snd (putCore (Fin n) m)))

def readyCost (m n : ℕ) := cellW n + 3*gridW m n

theorem core_valid (z : Cells d n K) (B : Basic m K) :
    Eval (core n m d) (fun a => UniformMM.graph (z.get a),B.buf)
      ((1 : Sq n K),(fun a => UniformMM.graph (z.get a)),tabCore (Fin n) B)
        (readyCost m n) := by
  have h : Eval (Extension.numeral (Fin n) true :
      Code (Both (encode (Fin n) (Point d)) (Buf m)) _)
      (fun a => UniformMM.graph (z.get a),B.buf) (1 : Sq n K) (cellW n) := by
    conv_rhs => rw [← Fintype.card_fin n]
    unfold cellW Code.matCost
    apply Eval.table
    intro i
    apply Eval.table
    intro j
    simp [Eval,exec,Code.run,Run.step,Matrix.one_apply]
  have hl : Eval (.fst : Code (Both (encode (Fin n) (Point d)) (Buf m)) _)
      (fun a => UniformMM.graph (z.get a),B.buf) (fun a => UniformMM.graph (z.get a)) 0 :=
    ⟨rfl,le_rfl⟩
  have hr : Eval (.snd : Code (Both (encode (Fin n) (Point d)) (Buf m)) _)
      (fun a => UniformMM.graph (z.get a),B.buf) B.buf 0 := ⟨rfl,le_rfl⟩
  have hf := h.pair (hl.pair (hr.seq (putCore_eval (I:=Fin n) B)))
  rw [Fintype.card_fin,zero_add,zero_add] at hf
  exact hf

def ForAllSymbols (P : Procedure d m) (Q : Side d m n) (c : ℕ) :=
  ∀ (K L : Type) [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    [IsAlgClosed L] (f : K →+* L) (B : Basic m K) (z : Cells d n K), Covers z →
  ∃ t : Fin d → L, Function.Injective t ∧
    let r := exec P (t,(B.map f).buf)
    Eval Q (fun a => UniformMM.graph (z.get a), B.buf) r.val (readyCost m n+c*r.work)

theorem side_code (P : Procedure d m) (hn : 0 < n)
    (hc : ∀ (K L : Type) [Field K] [Field L] [DecidableEq K] [DecidableEq L]
      (s : Spectrum (Fin n) K L), Correct s c (panels n).gates) :
    ∃ Q : Side d m n, ForAllSymbols P Q c := by
  obtain ⟨q,hq⟩ := compile (panels n).gates P
  refine ⟨(core n m d).seq (q.seq .snd),?_⟩
  intro K L _ _ _ _ _ f B Z hz
  obtain ⟨s,z,hg,hi,hs⟩ := hz L f
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let v : (encode (Fin n) (Request d m)) K :=
    ((fun a => UniformMM.graph (Z.get a)),tabCore (Fin n) B)
  let u : Fin n → Request d m L := fun i => (z i,(B.map f).buf)
  have hm := hq K L s c (hc K L s) 1 v u s.valid_one
    (fun i _ => ⟨hs i,tabCore_rel B hg i⟩)
  obtain ⟨i,hl⟩ := hm.1.ex
  obtain ⟨_,hy,hw⟩ := hm.2 i hl
  let r := exec q ((1 : Sq n K),v)
  let t := exec P (u i)
  have he : r.val.2 = t.val := Prod.ext hy.1 (funext hy.2)
  have ho : Eval q ((1 : Sq n K),v) (r.val.1,t.val) (c*t.work) :=
    ⟨Prod.ext rfl he,hw⟩
  have h₁ : Eval (.snd : Code (Both (Extension.Block (Fin n)) (Reply m)) _)
      (r.val.1,t.val) t.val 0 := ⟨rfl,le_rfl⟩
  exact ⟨z i,hi i,(core_valid Z B).seq (ho.seq h₁)⟩

end Rank2.UniformExtension
