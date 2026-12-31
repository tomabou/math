import Rank2.OnlineBatch.Routing

/-! Binary threshold dispatch. The physical loop saturates at its actual
input, avoiding a power of two whose exponent is a group cardinality.
Equality of runs below includes the original branch-by-branch tariff. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {c : ℕ}

def doubling : ℕ → Run ℕ
  | 0 => .step 1 8
  | n+1 =>
    let t := doubling n
    ⟨t.val+t.val,t.work+12,t.peak⟩

theorem doubling_ok (n : ℕ) :
    (doubling n).val=2^n ∧ (doubling n).work ≤ listCost 1 n ∧ (doubling n).peak=0 := by
  have h : (doubling n).val=2^n ∧ (doubling n).work ≤ 12*n+8 ∧ (doubling n).peak=0 := by
    induction n with
    | zero => exact ⟨rfl,le_rfl,rfl⟩
    | succ n ih =>
      simp only [doubling,Nat.pow_succ,ih.1,Nat.mul_two,ih.2.2,true_and,and_true]
      omega
  have ha : 2 ≤ limit n := by unfold limit; omega
  have hb := Nat.mul_le_mul_right (n+1) (Nat.mul_le_mul_left 512 ha)
  exact ⟨h.1,h.2.1.trans (by rw [listCost,Nat.one_mul];omega),h.2.2⟩

theorem Toll.readBits (n b : ℕ) : Toll (Flow.readBits n b) n := by
  induction n generalizing b with
  | zero => rw [Flow.readBits];exact Toll.ret _
  | succ n ih =>
    rw [Flow.readBits]
    exact Toll.weaken (Toll.test (ih _) (ih _) (AtLeast.none _)) (by omega)

/-- Implement the binary decisions without materializing their initial
threshold. Each step appends a one and saturates at u.
The budget is the original 12 for doubling plus 84 for a branch. -/
def capOnes (u : ℕ) : ℕ → Run ℕ
  | 0 => .step 0 8
  | n+1 =>
    let r := capOnes u n
    .step (min u (r.val + r.val + 1)) (r.work+96)

theorem capOnes_run (u n : ℕ) :
    capOnes u n = .step (min u (2^n-1)) (96*n+8) := by
  induction n with
  | zero => simp [capOnes]
  | succ n ih =>
    have hp := Nat.two_pow_pos n
    rw [capOnes,ih,pow_succ]
    simp only [Run.step,Nat.mul_succ]
    congr 1
    omega

def readClamped (n b x : ℕ) : Run (ℕ × ℕ) :=
  let r := capOnes (x-b) n
  .step (b+r.val,x) (r.work+24)

theorem clamped_run (n b x : ℕ) :
    readClamped n b x = .step (b + min (x-b) (2^n-1),x) (96*n+32) := by
  rw [readClamped,capOnes_run]
  rfl

namespace EF
@[macro_inline] def readPower (n b m : ℕ) (he : m=2^n) (hc : 2 ≤ c := by decide) :
    EF (Flow.readBits n b) c 1 :=
  descend (P:=fun n => ∀ b m, m=2^n → EF (Flow.readBits n b) c 1)
    (fun _ b _ _ => by rw [Flow.readBits];exact ret b)
    (fun n ih b m he => by
      let k := m/2
      have hk : k = 2^n := by simp [k,he,Nat.pow_succ]
      rw [Flow.readBits,← hk]
      exact (EF'.test (EC.le (EC.number (b+k) (by omega)) EC.arg hc)
        (fun _ => ih () (b+k) k hk) (fun _ => ih () b k hk) hc).mono le_rfl (by omega))
    n b m he

variable {K : Type} [Field K] [DecidableEq K]

private theorem mpr_run {p q : Flow Index Index ℕ} (e : p=q) (f : EF q c 1)
    (h : K → ℕ) (x : ℕ) :
    (Eq.mpr (congrArg (fun s => EF s c 1) e) f).run h x = f.run h x := by
  subst q
  rfl

theorem readPower_run (n b m : ℕ) (he : m=2^n) (hc : 2 ≤ c) (h : K → ℕ) (x : ℕ) :
    ((readPower n b m he hc).run h x) =
      .step (b + min (x-b) (2^n-1),x) (84*n+8) := by
  induction n generalizing b m with
  | zero =>
    have eq : Flow.readBits 0 b = Flow.ret b := by rw [Flow.readBits]
    apply (mpr_run eq (ret (c:=c) b) h x).trans
    simp only [pow_zero,Nat.sub_self,Nat.min_zero,Nat.add_zero]
    rfl
  | succ n ih =>
    have hg : m/2 = 2^n := by simp [he,pow_succ]
    let step := fun j => Flow.test (.le (.number (b+j)) .arg)
      (Flow.readBits n (b+j)) (Flow.readBits n b)
    have e₁ : Flow.readBits (n+1) b = step (2^n) := by rw [Flow.readBits]
    have e₂ := congrArg step hg.symm
    let u := readPower n (b+m/2) (m/2) hg hc
    let v := readPower n b (m/2) hg hc
    let f : EF (step (m/2)) c 1 :=
      (EF'.test (EC.le (EC.number (b+m/2) (by omega)) EC.arg hc)
        (fun _ => u) (fun _ => v) hc).mono le_rfl (by omega)
    have h₁ := mpr_run e₁ (Eq.mpr (congrArg (fun s => EF s c 1) e₂) f) h x
    apply (h₁.trans (mpr_run e₂ f h x)).trans
    let r := if b+m/2 ≤ x then u.run h x else v.run h x
    suffices (⟨r.val,68+r.work+16,r.peak⟩ : Run (ℕ × ℕ)) =
        .step (b + min (x-b) (2^(n+1)-1),x) (84*(n+1)+8) by
      change (chain (.step (decide (b+m/2 ≤ x)) 68)
        (fun y => if y then u.run h x else v.run h x)) = _
      simpa only [r,chain,Run.step,decide_eq_true_eq,Nat.zero_max] using this
    have hp := Nat.two_pow_pos n
    simp only [r,u,v,ih]
    simp only [hg,pow_succ]
    split <;> simp only [Run.step,Run.mk.injEq,Prod.mk.injEq,and_true] <;> omega

theorem doubling_work (n : ℕ) : (doubling n).work=12*n+8 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [doubling]
    dsimp only
    omega

/-- Comparison implementation. Only needed in proofs. -/
private noncomputable def referenceBits (n b : ℕ) (hc : 3 ≤ c := by decide) :
    EF (Flow.readBits n b) c 3 :=
  (EF'.prepareEq (view:=id) (fun _ => doubling n)
    (doubling_ok n).1 (doubling_ok n).2.1 (doubling_ok n).2.2
    (fun m h => readPower (c:=c-1) n b m h (by omega)) (Toll.readBits n b)).mono
    (by omega) le_rfl

theorem reference_run (n b : ℕ) (hc : 3 ≤ c) (h : K → ℕ) (x : ℕ) :
    (referenceBits n b hc).run h x = readClamped n b x := by
  simp only [referenceBits,EF'.mono,EF'.prepareEq,readPower_run,clamped_run,
    (doubling_ok _).2.2,doubling_work,Run.step,Nat.zero_max,Run.mk.injEq,and_true,true_and]
  omega

@[macro_inline] def readBits (n b : ℕ) (hc : 3 ≤ c := by decide) :
    EF (Flow.readBits n b) c 3 where
  run _ x := readClamped n b x
  ok := by
    intro K _ _ N h x y hx
    rw [← reference_run n b hc h x]
    exact (referenceBits n b hc).ok h hx
  same := fun _ _ _ => ⟨rfl,rfl⟩

@[macro_inline] def readLabels (I : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (n : ℕ) (hc : 10+Listing.fee I+(Listing.fee I+1+1) ≤ c := by decide) :
    EF' (Flow.readLabels I n) (Slots.view id) c
      (1+Listing.fee I+1+(Listing.fee I+1+1)+1) :=
  EF.everyConst (p:=fun i => (Flow.readBits n 0).runOn (.atIdx .arg i)) 0
    (fun i => (readBits (c:=c-Listing.fee I-(Listing.fee I+1+1)) n 0 (by omega)).runOn
      (EC.atIdx EC.arg i (by omega))) hc

end EF
end Rank2.Online
