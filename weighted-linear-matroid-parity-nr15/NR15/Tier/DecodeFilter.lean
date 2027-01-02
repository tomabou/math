import NR15.Tier.DecodeJoin
/-! Keep only nonempty lists of original indices. A global empty
answer is inserted once, independently of the flat solver. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Decode
open NR53 Finset NR15.Root.DNS NR15.Root.DNS.RangeCheck NR15.Run
open NR15.Root.Flag (Sequence)
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {p h n m k : ℕ} {J : Selection p} {K : Selection (p+h)}
  {M : Mem Stack} {a : Stack} {e : I → ℕ} {o : I → I}
  {d : I → Selection m} {X : Finset I} {w : Sequence I F} {y : OA.Output}
  {t : ℝ}

def check (p : ℕ) (a : Stack) (k : ℕ) :=
  NR53.scan true (fun j b => b && decide (a.2 j < p)) k
def eligible (p : ℕ) (a : Stack) :=
  decide (0 < a.1) && check p a a.1

theorem check_ok (p : ℕ) (a : Stack) (k : ℕ) :
    check p a k = true ↔ ∀ j < k, a.2 j < p := by
  induction k with
  | zero => simp [check,NR53.scan]
  | succ k ih =>
    rw [show check p a (k+1) = (check p a k && decide (a.2 k < p)) from rfl,
      Bool.and_eq_true,ih,decide_eq_true_eq]
    exact ⟨fun ⟨d,b⟩ j m => (Nat.lt_succ_iff_lt_or_eq.mp m).elim (d j)
      (fun h => h.symm ▸ b),fun h => ⟨fun j m => h j (by omega),h _ (by omega)⟩⟩

theorem cast_mem (w : Stack.Lists a (K.image Fin.val)) (i : Fin p) :
    i ∈ Sparse.touched p a ↔ Fin.castAdd h i ∈ K := by
  rw [Sparse.mem_touch]
  constructor
  · rintro ⟨k,m,e⟩
    obtain ⟨l,u,d⟩ := mem_image.mp (w.get m)
    exact (show l = Fin.castAdd h i from Fin.ext (d.trans e)) ▸ u
  intro q
  exact w.exists (mem_image_of_mem _ q)

theorem decode (w : Stack.Lists a (K.image Fin.val)) (r : unextended h J = K) :
    Sparse.touched p a = J := by
  ext i
  rw [cast_mem w,← r,unextended,Extra.mem_first]

theorem admit_of (w : Stack.Lists a (K.image Fin.val)) (r : unextended h J = K)
    (s : J ≠ ∅) : eligible p a = true := by
  rw [eligible,Bool.and_eq_true,decide_eq_true_eq,check_ok]
  constructor
  · rw [w.2,card_image_of_injective _ Fin.val_injective,← r,unextended,Extra.count,
      card_empty,add_zero]
    exact card_pos.mpr (nonempty_iff_ne_empty.mpr s)
  intro j m
  obtain ⟨i,u,e⟩ := mem_image.mp (w.get m)
  rw [← e]
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  rw [← r] at u
  cases i with
  | inl j => exact j.isLt
  | inr j => exact (notMem_empty _ ((Extra.mem_last J (∅ : Selection h) j).mp u)).elim

theorem admit_to (w : Stack.Lists a (K.image Fin.val)) (v : eligible p a = true) :
    let J := Sparse.touched p a
    unextended h J = K ∧ J ≠ ∅ ∧ a.1 = J.card := by
  rw [eligible,Bool.and_eq_true,decide_eq_true_eq,check_ok] at v
  rcases plain K with ⟨J,r⟩|⟨i,r⟩
  · dsimp only
    rw [decode w r]
    have q : a.1 = J.card := by
      rw [w.2,card_image_of_injective _ Fin.val_injective,← r,unextended,Extra.count,
        card_empty,add_zero]
    exact ⟨r,nonempty_iff_ne_empty.mp (card_pos.mp (v.1.trans_eq q)),q⟩
  obtain ⟨k,m,e⟩ := w.exists (mem_image_of_mem _ r)
  have z := v.2 k m
  rw [e,Fin.val_natAdd] at z
  omega

end NR15.Tier.Study.Decode
