import Rank2.Extension.Load

/-! Compiling a procedure that expects distinct field elements into one
which receives only a list of natural-number residues, for a small prime. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Run

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] {s : Spectrum I K L} {w : ℕ} {k : Kernels I}
  {A B C : Wire}
open Matrix Code

variable {d m p h : ℕ}

/-- The final code uses the same extension and embedding for the whole
execution, even if many zero tests restricted the available coordinates. -/
def EmulatesAt (p : Procedure d m) (q : Procedure d m)
    (f : K →+* L) (B : Basic m K) (a c : ℕ) :=
  ∃ z : Fin d → L, Function.Injective z ∧
    let r := exec q (residues d K,B.buf)
    let t := exec p (z,(B.map f).buf)
    r.val = t.val ∧ r.work ≤ a + c*t.work

def Branch (p : ℕ) (P Q : Procedure d m) (a c : ℕ) :=
  ∀ (K L : Type) [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    [CharP K p] [IsAlgClosed L] (f : K →+* L) (B : Basic m K),
    EmulatesAt P Q f B a c

theorem Branch.weak {P Q : Procedure d m} {a c a' c' : ℕ} (hb : Branch p P Q a c)
    (ha : a ≤ a') (hc : c ≤ c') : Branch p P Q a' c' := by
  intro K L _ _ _ _ _ _ f B
  obtain ⟨z,hz,he,hw⟩ := hb K L f B
  exact ⟨z,hz,he,hw.trans (Nat.add_le_add ha (Nat.mul_le_mul_right _ hc))⟩

theorem small [Fact p.Prime] {k : Kernels (Fin h)} (hk : Ready k w)
    (hh : h ≠ 0) (hp : p ≤ d) (hd : d ≤ p^h) (P : Procedure d m) :
    ∃ Q, Branch p P Q (loadW m d h) (18*w+6) := by
  obtain ⟨T,hT,hz⟩ := symbols hh hd
  have htd := fun a i j => (hT a i j).trans_le hp
  obtain ⟨q,hq⟩ := compile k.mkKit P
  refine ⟨(load T htd m).seq (q.seq .snd),?_⟩
  intro K L _ _ _ _ _ _ f B
  obtain ⟨s,z,hg,hi,hs⟩ := hz K L f
  let _ : Nonempty (Fin h) := ⟨⟨0,Nat.pos_of_ne_zero hh⟩⟩
  let v : (encode (Fin h) (Request d m)) K := ((fun a => rebase (T a) K),tabCore (Fin h) B)
  let u : Fin h → Request d m L := fun i => (z i,(B.map f).buf)
  have hm := hq K L s _ (Kernels.correct s hk) 1 v u s.valid_one
    (fun i _ => ⟨hs i,tabCore_rel B hg i⟩)
  obtain ⟨i,hl⟩ := hm.1.ex
  obtain ⟨_,hy,hw⟩ := hm.2 i hl
  let r := exec q ((1 : Sq (Fin h) K),v)
  let t := exec P (u i)
  have he : r.val.2 = t.val := Prod.ext hy.1 (funext hy.2)
  have ho : Eval q ((1 : Sq (Fin h) K),v) (r.val.1,t.val) ((18*w+6)*t.work) :=
    ⟨Prod.ext rfl he,hw⟩
  have h₁ : Eval (.snd : Code (Both (Block (Fin h)) (Reply m)) _)
      (r.val.1,t.val) t.val 0 := ⟨rfl,le_rfl⟩
  have hf := (load_eval T htd B).seq (ho.seq h₁)
  rw [Fintype.card_fin] at hf
  exact ⟨z i,hi i,hf⟩

end Rank2.Extension
