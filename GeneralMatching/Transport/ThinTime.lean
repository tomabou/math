import GeneralMatching.Transport.Thin
import BinaryNear.Time

/-! テスト列、再着色、辺の復元、併合を含む全巡回の基本操作数。 -/
namespace GM.Trans
open WM WM.Root WM.BinaryNear WM.Machine WM.Machine.Code
open WM.Flow (Changes)
noncomputable section

abbrev Params := (ℕ × ℕ) × Changes

variable {U L q : ℕ} {d : Changes} {l : ListE} {z : Split} {t : Near.Plan}

namespace P

def check (t : Near.Plan) : Code ℝ (fun x : Params × Split × Trial =>
    Trans.check t x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2) :=
  let key := arg.fst.fst
  let l := ((key.snd.pair arg.snd.snd).pair arg.snd.fst).seq BinaryNear.P.prices
  let i := key.fst.pair (key.snd.pair (arg.fst.snd.pair l))
  (key.pair ((i.seq (P.reduce t)).pair arg.snd.fst)).seq BinaryNear.P.retained

def pass (t : Near.Plan) : Code ℝ (fun x : Params × Split =>
    Trans.pass t x.1.1.1 x.1.1.2 x.1.2 x.2) :=
  (arg.fst.fst.fst.seq BinaryNear.P.schedule).scan arg.snd
    ((arg.fst.fst.pair arg.snd).seq (check t))

def roundStep (t : Near.Plan) : Code ℝ (fun x : Params × Split =>
    Trans.roundStep t x.1.1.1 x.1.1.2 x.1.2 x.2) :=
  ((arg.fst.fst.fst.binary (atom .oneI) .plusI).pair (pass t)).seq BinaryNear.P.merge

def rolls (t : Near.Plan) : Code ℝ (fun x : Params × ListE =>
    (Trans.roundStep t x.1.1.1 x.1.1.2 x.1.2)^[BinaryNear.fuel x.1.1.1] ([],x.2)) :=
  times (n:=fun x : Params × ListE => BinaryNear.fuel x.1.1.1)
    (z:=fun x => ([],x.2))
    (f:=fun x => Trans.roundStep t x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.2)
    (arg.fst.fst.fst.seq BinaryNear.P.fuel) ((atom .nil).pair arg.snd)
    ((arg.fst.fst.pair arg.snd).seq (roundStep t))

def thin (t : Near.Plan) : Code ℝ (fun x : Params × ListE =>
    Trans.thin t x.1.1.1 x.1.1.2 x.1.2 x.2) := (rolls t).seq BinaryNear.P.all

theorem check_time (good : Near.Good t L) (h : Data L q U d (all z)) (u : Trial) :
    (check t).time (((L,q),d),z,u) ≤ singleFee L (Near.normal t L) := by
  obtain ⟨_,_,len,spent⟩ := h.checked good u
  have restore := BinaryNear.P.retained_time L q (Trans.reduce t (L,q,d,prices q u z)) z
  have paint := BinaryNear.P.prices_time q u z
  have lim₁ := Nat.mul_le_mul_left (764*L+330) len
  have lim₂ := Nat.mul_le_mul_left (302*L+270) h.length
  have lim₃ := h.length
  unfold singleFee Near.normal check
  scalar_time
  ring_nf at restore lim₁ lim₂ ⊢
  omega

theorem pass_time (good : Near.Good t L) (h : Data L q U d (all z)) :
    (pass t).time (((L,q),d),z) ≤ batchFee L (Near.normal t L) := by
  have schedule := BinaryNear.P.schedule_time L
  unfold pass batchFee
  apply le_trans (scan_inv _ _ _ _ (singleFee L (Near.normal t L)+44)
    (fun _ y => Data L q U d (all y)) h ?_)
  · scalar_time; rw [tests_length]; simp only [Nat.add_mul]; omega
  · intro i _ _ _ y hy
    refine ⟨?_,(hy.checked good i).1⟩
    have spent := check_time good hy i
    scalar_time; omega

theorem round_time (good : Near.Good t L) (h : Data L q U d (all z)) :
    (roundStep t).time (((L,q),d),z) ≤ roundFee L (Near.normal t L) := by
  have checks := pass_time good h
  have next : Data L q U d (all (Trans.pass t L q d z)) :=
    (many_checks good h (tests (BinaryNear.bound L))).1
  have links := (BinaryNear.P.merge_time (L+1) (Trans.pass t L q d z)).trans
    (show mergeFee (L+1) (all (Trans.pass t L q d z)).length ≤ mergeFee (L+1) (2^L)
     from Nat.add_le_add_right (Nat.mul_le_mul_left _ next.length) _)
  unfold roundStep roundFee
  scalar_time; omega

theorem rolls_time (good : Near.Good t L) (h : Data L q U d l) :
    (rolls t).time (((L,q),d),l) ≤ (7+(roundFee L (Near.normal t L)+30))*BinaryNear.fuel L+100 := by
  unfold rolls
  apply le_trans (times_inv _ _ _ _ (fun z => Data L q U d (all z) ∧ Free z.1)
    (roundFee L (Near.normal t L)+30) ?_ ?_)
  · unfold BinaryNear.P.fuel; scalar_time; rw [nat_time]; omega
  · exact ⟨h,Free.empty⟩
  · rintro y ⟨hy,hf⟩
    obtain ⟨h₁,h₂,_⟩ := round_spec good hy hf
    refine ⟨?_,h₁,h₂⟩
    have spent := round_time good hy
    scalar_time; omega

theorem thin_time (good : Near.Good t L) (h : Data L q U d l) :
    (thin t).time (((L,q),d),l) ≤ thinFee L (Near.normal t L) := by
  have hr := rolls_time good h
  have ha := BinaryNear.P.all_time ((Trans.roundStep t L q d)^[BinaryNear.fuel L] ([],l))
  have hl := (thin_spec good h).1.length
  unfold Trans.thin at hl
  unfold thin thinFee
  scalar_time
  omega

end P

def forest (t : Near.Plan) (i : Task) :=
  Trans.thin t i.1 i.2.1 i.2.2.1 (reduce t i)

def P.forest (t : Near.Plan) : Code ℝ (Trans.forest t) :=
  (((arg.fst.pair arg.snd.fst).pair arg.snd.snd.fst).pair (P.reduce t)).seq (P.thin t)

theorem forest_spec (good : Near.Good t L) (h : Data L q U d l) :
    let m := forest t (L,q,d,l)
    Data L q U d m ∧ Free m ∧ m ⊆ l ∧
    (∀ y, Bal U d m y → FlowLP.Optimal front back l.toFinset (rhs U d) wt (lift0 m y)) ∧
    (P.forest t).time (L,q,d,l) ≤ BinaryNear.price L (Near.normal t L) := by
  obtain ⟨x,opt⟩ := h.opt
  obtain ⟨sub,keep,⟨p,flat⟩,fee⟩ := h.cut good opt
  let r := reduce t (L,q,d,l)
  have saved := restrict_bal sub.subset opt.bal keep
  have ok := h.sub sub ⟨_,saved⟩
  obtain ⟨hg,hf,hs⟩ := thin_spec good ok
  refine ⟨hg,hf,hs.trans sub.subset,?_,?_⟩
  · intro y hy
    have eq (m : ListE) (hm : m ⊆ r) (z : Item → ℕ) (hz : Bal U d m z) :
        FlowLP.cost m.toFinset z wt = rhs U d p := by
      apply Eq.trans _ (hz p)
      exact FlowLP.cost_eq (fun i hi _ => (flat i (hm (List.mem_toFinset.mp hi))).symm)
    refine ⟨lift_bal (hs.trans sub.subset) hy,fun w hw => ?_⟩
    simp only [forest] at hy ⊢
    rw [lift_cost (hs.trans sub.subset),eq _ hs _ hy,← eq r (List.Subset.refl _) _ saved]
    apply le_trans _ (opt.min w hw)
    apply le_of_eq
    apply Finset.sum_subset (fun _ hi => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp hi)))
    intro i hi hn
    have hz : x i = 0 := by_contra fun ne =>
      hn (List.mem_toFinset.mpr (keep i (List.mem_toFinset.mp hi) ne))
    simp [hz]
  · have ht := P.thin_time good ok
    unfold P.forest BinaryNear.price Near.normal
    unfold Near.normal at ht
    scalar_time
    omega

end
end GM.Trans
