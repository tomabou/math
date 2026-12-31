import Rank2.Forest.GridWorker

/-! Simulation over small fields, including the third scalar supplied
by the user. All returned coordinates are Boolean or natural-valued.
Consequently a single live component certifies the whole output. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Extension Pencil Code Run

variable {full : Bool} {n p m d k r w t C : ℕ} {K L : Type} [Field K] [Field L]
    {P : Worker d n p m} {H : ℕ → ℕ}

def load (T : Fin d → Sq (Fin k) ℕ) (ht : ∀ a i j, T a i j < d) (n p m : ℕ) :
    Code (Ask d n p m) (Both (Primal.Cell k) (encode (Fin k) (Ask d n p m))) :=
  .pair (numeral (Fin k) true) (.pair (.seq .fst (putSymbols T ht))
    (.pair (.seq (.seq .snd .fst) (Primal.putData n p m k)) (ground (Fin k) (.seq .snd .snd))))

theorem load_eval [DecidableEq K] (T : Fin d → Sq (Fin k) ℕ) (ht : ∀ a i j, T a i j < d)
    (a : Data n p m K) (α : K) :
    Eval (load T ht n p m) (residues d K,a,α)
      ((1 : Sq (Fin k) K), (fun i => rebase (T i) K),Primal.tabData k a,Matrix.scalar (Fin k) α)
      (Primal.loadW d n p m k + cellW k) := by
  let x : Ask d n p m K := (residues d K,a,α)
  have h : Eval (numeral (Fin k) true : Code (Ask d n p m) _) x
      (1 : Sq (Fin k) K) (cellW (Fintype.card (Fin k))) := by
    apply Eval.table
    intro i
    apply Eval.table
    intro j
    simp [Eval,exec,Code.run,Run.step,Matrix.one_apply]
  have h₁ : Eval (.fst : Code (Ask d n p m) _) x (residues d K) 0 := ⟨rfl,le_rfl⟩
  have h₂ : Eval (.seq .snd .fst : Code (Ask d n p m) _) x a 0 := ⟨rfl,le_rfl⟩
  have h₃ : Eval (.seq .snd .snd : Code (Ask d n p m) _) x α 4 :=
    ⟨rfl,Nat.zero_le _⟩
  have he := h.pair ((h₁.seq (symbols_eval T ht)).pair
    ((h₂.seq (Primal.putData_eval (k := k) a)).pair (ground_eval (I := Fin k) h₃)))
  rw [Fintype.card_fin,zero_add,zero_add] at he
  rw [Primal.loadW,Nat.add_assoc,Nat.add_assoc]
  exact he

def Branch (full : Bool) (r : ℕ) (Q : Worker d n p m) (w : ℕ) :=
  ∀ (K L : Type) [Field K] [Field L] [DecidableEq K] [CharP K r] [IsAlgClosed L]
    (_f : K →+* L) (a : Data n p m K) (α : K), Third α →
    let t := exec Q (residues d K,a,α)
    Valid full a α t.val ∧ t.work ≤ w

theorem small [Fact r.Prime] {u : Kernels (Fin k)} (hu : Extension.Ready u t)
    (hk : 0 < k) (hp : r ≤ d) (hd : d ≤ r^k) (hP : Does full P w H) :
    ∃ Q : Worker d n p m,
      Branch full r Q (Primal.loadW d n p m k + cellW k + (18*t+6)*w) := by
  obtain ⟨T,hT,hz⟩ := Primal.symbols hk.ne' hd
  have htd := fun a i j => (hT a i j).trans_le hp
  obtain ⟨q,hq⟩ := compile u.mkKit P
  refine ⟨(load T htd n p m).seq (q.seq .snd),?_⟩
  intro K L _ _ _ _ _ f a α hα
  let _ : DecidableEq L := Classical.decEq _
  obtain ⟨U,hU,z,hi,hs⟩ := hz K L f
  let s := splitting f U hU
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let v : (encode (Fin k) (Ask d n p m)) K :=
    ((fun a => rebase (T a) K),Primal.tabData k a,Matrix.scalar (Fin k) α)
  let b : Fin k → Ask d n p m L := fun i => (z i,extend f a,f α)
  have hm := hq K L s _ (Kernels.correct s hu) 1 v b s.valid_one
    (fun i _ => ⟨hs i,Primal.tabData_rel a (split_ground f U hU) i,split_ground f U hU α i⟩)
  let e := exec q ((1 : Sq (Fin k) K),v)
  obtain ⟨i,hli⟩ := hm.1.ex
  obtain ⟨_,hy,hw⟩ := hm.2 i hli
  have hl : InputBound none 0 (extend f a) :=
    ⟨fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
  obtain ⟨Y,hx,hR⟩ := hP L none 0 (z i) (extend f a) (f α) ⟨hi i,fun _ => le_rfl⟩ hl
    (hα.map f) le_rfl
  have hX : (exec P (b i)).val = Y := hx.1
  rw [hX] at hy
  have hY : e.val.2 = Y := Prod.ext (Primal.record_eq hy.1) (funext hy.2)
  have hv : Eval q ((1 : Sq (Fin k) K),v) e.val ((18*t+6)*w) :=
    ⟨rfl,hw.trans (Nat.mul_le_mul_left _ hx.2.1)⟩
  have hr : Eval (.snd : Code (Both (Primal.Cell k) (encode (Fin k) (Response n p m))) _)
      e.val Y 0 := ⟨hY,le_rfl⟩
  have hf := (load_eval T htd a α).seq (hv.seq hr)
  rw [add_zero] at hf
  dsimp only
  rw [hf.1]
  exact ⟨hR.descend,hf.2⟩

end Rank2.Triple
