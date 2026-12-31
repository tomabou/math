import Rank2.Forest.PrimalAlphabet

/-! Each live coordinate gives the same rank and three masks. A single
joint eigenvector decodes the entire tuple, with all coordinates
corresponding to one consistent execution over the extension. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Matrix Extension Pencil Code Run

variable {R : ResultLaw} {n p m d k r w t C : ℕ} {K L : Type} [Field K] [Field L]
    {a : Data n p m K} {y : Report n p m} {Z : Pack m k K}
    {f : K →+* L} {U : Sq (Fin k) L} {hU : IsUnit U.det}
    {P : Worker d n p m} {H : ℕ → ℕ}

def Over (R : ResultLaw) (f : K →+* L) (a : Data n p m K) (Y : Solution n p m k K) :=
  R.recorded a Y.1 ∧ (∃ x, Decodes f Y.2 x) ∧
    ∀ x, Decodes f Y.2 x → R.realizes (extend f a) Y.1 x

theorem over_of_live (hv : (splitting f U hU).Valid (Matrix.of Z.1))
    (hl : ∀ j, (splitting f U hU).Live (Matrix.of Z.1) j →
      ∃ x, R.realizes (extend f a) y x ∧
        ∀ i, (splitting f U hU).See j (Matrix.of (Z.2 i)) (x i)) :
    Over R f a (k := k) (y,Z) := by
  classical
  let s := splitting f U hU
  have hh (j : Fin k) : ∃ x, s.Live (Matrix.of Z.1) j →
      R.realizes (extend f a) y x ∧ ∀ i, s.See j (Matrix.of (Z.2 i)) (x i) := by
    by_cases he : s.Live (Matrix.of Z.1) j
    · obtain ⟨x,hx⟩ := hl j he
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun hj => (he hj).elim⟩
  choose x hx using hh
  have hs : Represents s Z x := ⟨hv,fun j hj => (hx j hj).2⟩
  obtain ⟨j,hj⟩ := hv.ex
  refine ⟨R.descend (R.record (hx j hj).1),hs.exists_decode,fun z hz => ?_⟩
  obtain ⟨i,hi,rfl⟩ := hs.coordinate hz
  exact (hx i hi).1

theorem record_eq {s : Spectrum (Fin k) K L} {i : Fin k}
    {z : Report n p m} (h : Rel s i (Record n p m) y z) : y = z :=
  Prod.ext h.1 (Prod.ext (funext h.2.1) (Prod.ext (funext h.2.2.1) (funext h.2.2.2)))

def rejoin (n p m k : ℕ) :
    Code (Both (Cell k) (encode (Fin k) (Tuple n p m))) (Solution n p m k) :=
  .pair (.seq .snd .fst) (.pair .fst (.seq .snd .snd))

def Branch (R : ResultLaw) (r : ℕ) (Q : Compose d n p m k) (w : ℕ) :=
  ∀ (K L : Type) [Field K] [Field L] [DecidableEq K] [CharP K r] [IsAlgClosed L]
    (f : K →+* L) (a : Data n p m K),
    let t := exec Q (residues d K,a)
    Over R f a t.val ∧ t.work ≤ w

theorem small [Fact r.Prime] {u : Kernels (Fin k)} (hu : Extension.Ready u t)
    (hk : 0 < k) (hp : r ≤ d) (hd : d ≤ r^k) (hP : Does R P w H) :
    ∃ Q : Compose d n p m k, Branch R r Q (loadW d n p m k + (18*t+6)*w) := by
  obtain ⟨T,hT,hz⟩ := symbols hk.ne' hd
  have htd := fun a i j => (hT a i j).trans_le hp
  obtain ⟨q,hq⟩ := compile u.mkKit P
  refine ⟨(load T htd n p m).seq (q.seq (rejoin n p m k)),?_⟩
  intro K L _ _ _ _ _ f a
  let _ : DecidableEq L := Classical.decEq _
  obtain ⟨U,hU,z,hi,hs⟩ := hz K L f
  let s := splitting f U hU
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let v : (encode (Fin k) (Ask d n p m)) K :=
    ((fun a => rebase (T a) K),tabData k a)
  let b : Fin k → Ask d n p m L := fun i => (z i,extend f a)
  have hm := hq K L s _ (Kernels.correct s hu) 1 v b s.valid_one
    (fun i _ => ⟨hs i,tabData_rel a (split_ground f U hU) i⟩)
  let e := exec q ((1 : Sq (Fin k) K),v)
  let y : Report n p m := e.val.2.1
  let Z : Pack m k K := (e.val.1,e.val.2.2)
  have he (i : Fin k) (hl : s.Live (Matrix.of Z.1) i) :
      e.work ≤ (18*t+6)*w ∧
      ∃ x, R.realizes (extend f a) y x ∧ ∀ j, s.See i (Matrix.of (Z.2 j)) (x j) := by
    obtain ⟨_,hy,hw⟩ := hm.2 i hl
    have hl' : InputBound none 0 (extend f a) :=
      ⟨fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
    obtain ⟨Y,x,hx,hR⟩ := hP L none 0 (z i) (extend f a) ⟨hi i,fun _ => le_rfl⟩ hl'
    have hX : (exec P (b i)).val = (Y,x) := hx.1
    rw [hX] at hy
    have hY : y = Y := record_eq hy.1
    exact ⟨hw.trans (Nat.mul_le_mul_left _ hx.2.1),x,hY.symm ▸ hR,hy.2⟩
  have ho : Over R f a (k := k) (y,Z) :=
    over_of_live (U := U) (hU := hU) hm.1 (fun i hl => (he i hl).2)
  obtain ⟨i,hli⟩ := hm.1.ex
  have hv : Eval q ((1 : Sq (Fin k) K),v) e.val ((18*t+6)*w) := ⟨rfl,(he i hli).1⟩
  have hr : Eval (rejoin n p m k) e.val (y,Z) 0 := ⟨rfl,le_rfl⟩
  have hf := (load_eval T htd a).seq (hv.seq hr)
  rw [add_zero] at hf
  dsimp only
  rw [hf.1]
  exact ⟨ho,hf.2⟩

end Rank2.Primal

