import WLMI.Recursion.LongGrade

/-! # Basic logarithmic factors, the tree of bases and the sampling parameters -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Long
open Function Model LV WLMI.Flag WLMI.Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {n r u J L i s d m j k h l N a b c g t B : ℕ}

open Rapid
variable {F : Sharp} {W : Spine.Supply} {M : MM.Shapes} {S : MM.Square}

structure Rates (F : Sharp) (W : Spine.Supply) (M : MM.Shapes) (S : MM.Square) (L B : ℕ) : Prop where
  min : 1000000000000 ≤ B
  log : 1000*(L+4) ≤ B
  fast : Local.speed F W M S ≤ B

namespace Rates
variable (p : Rates F W M S L B)
include p

theorem all (e : Region n r u J L) : Units B n u := ⟨p.min,e.pos,e.unit⟩

theorem height (e : Scale n J L) : Grade B n u (depth (n+n)) 1 0 0 :=
  Grade.log (by have := p.log; have := (logs_small e.top).1; unfold depth; omega)

theorem bins (e : Scale n J L) : Grade B n u (Rapid.bins (n+n)) 1 0 0 :=
  Grade.log (by have := p.log; have := (logs_small e.top).1; omega)

theorem count (n u : ℕ) : Grade B n u (samples L) 1 0 0 :=
  Grade.log (by have := p.log; unfold samples; omega)

theorem points (e : Scale n J L) (hs : s ≤ n+n+n) : Grade B n u (Ordering.levels s) 1 0 0 :=
  Grade.log ((Nat.clog_le_of_le_pow (hs.trans e.top)).trans (by have := p.log; omega))

theorem margin (J i n u : ℕ) : Grade B n u (plan J L i).margin 1 0 0 :=
  Grade.log ((Nat.sub_le _ _).trans (by have := p.log; change 60*(L+4) ≤ B; omega))

theorem slots (e : Region n r u J L) : Grade B n u (digits L) 3 0 0 := by
  have h₁ : Grade B n u (L+4) 1 0 0 := Grade.log (by have := p.log; omega)
  have h₂ : Grade B n u (L+2) 1 0 0 := Grade.log (by have := p.log; omega)
  unfold Tiers.digits stride
  estimate (p.all e)

theorem tree (e : Region n r u J L) (hs : s ≤ n+r) :
    Grade B n u (baseTime (Local.low F r) s r) 7 1 26 := by
  have hs₁ : Grade B n u (s+r+1) 1 1 0 := by
    refine ⟨?_⟩
    have ht : 4*n ≤ n*B := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by have := p.min; omega)
    simp only [pow_one,pow_zero,mul_one]
    have := e.big; have := e.hr; omega
  have hl : Grade B n u (logR r+1) 1 0 0 := Grade.log
    (by have := e.localBase.digits.2; have := p.log; omega)
  have hr : Grade B n u r 0 0 20 := Grade.dim e.rank
  have hv : Grade B n u (Local.low F r) 2 0 6 := by
    refine ⟨(Local.short F e.localBase).trans ?_⟩
    simp only [pow_zero,one_mul,sq]
    have := p.fast
    unfold Local.speed at this
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by have := p.min; omega) (by omega))
  unfold baseTime
  estimate (p.all e)

theorem sampled (e : Region n r u J L) : Grade B n u (draws n r u J L) 7 0 22 := by
  have hl : Grade B n u J 1 0 0 := Grade.log (by have := e.le; have := p.log; omega)
  have hr : Grade B n u r 0 0 20 := Grade.dim e.rank
  have hh := p.count n u
  have hu : Grade B n u (u^2) 0 0 2 := Grade.dim le_rfl
  refine Grade.transit (y:=u^2 * Survey.demand (r+r) J (samples L)) ?_ (min_le_right ..)
  unfold Survey.demand
  estimate (p.all e)

theorem tapeLength (e : Scale n J L) : Rapid.length (n+n) ≤ B*n := by
  have hs : 2^Rapid.bins (n+n) ≤ 2*(4*(n+n)) := MM.padded_side (by decide)
    (by have := e.pos; omega)
  have hb : (Rapid.bins (n+n)+1)*16 ≤ B := by
    have := (logs_small e.top).1; have := p.log; omega
  exact (Nat.mul_le_mul_left _ hs).trans (by rw [show 2*(4*(n+n)) = 16*n by ring,← mul_assoc]
                                             exact Nat.mul_le_mul_right _ hb)

end Rates
end WLMI.Skin.Long
end

/-! # A level of sampling and reverse substitution costs at most n u²⁸ times logarithms -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Long
open Function Model LV WLMI.Flag WLMI.Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {n r u J L i s d m j k h l N a b c g t B : ℕ}

open Rapid
variable {F : Sharp} {W : Spine.Supply} {M : MM.Shapes} {S : MM.Square} {D : ℕ}
namespace Rates
variable (p : Rates F W M S L B) (e : Region n r u J L)
include p e

theorem graph (hm : Grade B n u m 7 0 22) (hs : m ≤ n) :
    Grade B n u (Survey.sampleTime n m J) 18 1 22 := by
  have hn : Grade B n u n 0 1 0 := Grade.cols le_rfl
  have hj : Grade B n u J 1 0 0 := Grade.log (by have := p.log; have := e.le; omega)
  have hu : Grade B n u (n+m+1) 2 1 0 := by
    have hh : Grade B n u (n+n+1) 2 1 0 := by estimate (p.all e)
    exact hh.transit (by omega)
  unfold Survey.sampleTime graphTime
  refine Grade.transit (y:=100000*(n+m+1)*(J+1)+10000000000*(n*m+(m+1)*n*(J+1)^2)) ?_ ?_
  · estimate (p.all e)
  · rw [sq m]; gcongr

theorem logs : Grade B n u (Half.logs (depth (n+n)) (samples L) (Rapid.bins (n+n))) 8 0 0 := by
  have hh := p.height (u:=u) e.toScale
  have hj := p.bins (u:=u) e.toScale
  have hl := p.count n u
  unfold Half.logs
  estimate (p.all e)

theorem repair :
    Grade B n u (Recover.cost n r (depth (n+n)) (Rapid.bins (n+n))
      (samples L) (baseTime (Local.low F r) n r)) 25 1 26 := by
  have hn : Grade B n u n 0 1 0 := Grade.cols le_rfl
  have hr : Grade B n u r 0 0 20 := Grade.dim e.rank
  have hu := p.logs e
  have hh := p.tree e (s:=n) (by omega)
  have hl := p.count n u
  have hx := p.points (u:=u) e.toScale (s:=n+n) (by omega)
  have hb : Grade B n u (Three.bill n (Recover.plane (r+r)) (depth (n+n)) (samples L)
      (Rapid.bins (n+n))) 15 1 20 := by
    apply Grade.transit _ Three.charge
    unfold Recover.plane; estimate (p.all e)
  unfold Recover.cost Recover.fee Recover.time Far.priceFee
  estimate (p.all e)

theorem auxiliary (i : ℕ) :
    Grade B n u (Survey.budget (plan J L i) n (draws n r u J L) r (Rapid.length (n+n))
      (depth (n+n)) (Rapid.bins (n+n)) J (samples L)
      (baseTime (Local.low F r) (n+r) r) (baseTime (Local.low F r) n r) (stride L)) 40 1 28 := by
  have hn : Grade B n u n 0 1 0 := Grade.cols le_rfl
  have hj : Grade B n u J 1 0 0 := Grade.log (by have := p.log; have := e.le; omega)
  have hm : Grade B n u (draws n r u J L) 0 1 0 := Grade.cols (min_le_left ..)
  have hh := p.tree e (s:=n) (by omega)
  have ht := p.tree e (s:=n+r) (le_refl _)
  have hc := p.graph e (p.sampled e) (min_le_left ..)
  have hd := p.repair e
  have hg : Grade B n u (stride L) 1 0 0 := Grade.log (by unfold stride; have := p.log; omega)
  have he : Grade B n u (plan J L i).error 1 0 0 := Grade.log
    (by change 10*(L+4) ≤ B; have := p.log; omega)
  have ha := p.margin J i n u
  have hl := p.count n u
  have hv := p.points (u:=u) e.toScale (s:=n+n) (by omega)
  have hw : Grade B n u (Survey.size n) 1 0 0 := p.points e.toScale (s:=n) (by omega)
  have hN : Grade B n u (Rapid.length (n+n)) 1 1 0 :=
    ⟨by simpa only [pow_one,pow_zero,mul_one,mul_comm n] using p.tapeLength e.toScale⟩
  unfold Survey.budget Survey.frontTime Survey.plotTime Survey.polishTime Survey.price
    Survey.stepCost Far.priceFee
  simp only [bits,Source.cost]
  estimate (p.all e)

end Rates
end WLMI.Skin.Long
end

/-! # Cost of lifting a projection and of a rounded instance above the threshold -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Long
open Function Model LV WLMI.Flag WLMI.Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {n r u J L i s d m j k h l N a b c g t B : ℕ}

open Rapid
variable {F : Sharp} {W : Spine.Supply} {M : MM.Shapes} {S : MM.Square} {D : ℕ}
namespace Rates
variable (p : Rates F W M S L B) (e : Region n r u J L)
include p e

theorem lifting (i : ℕ) :
    Grade B n u (Split.fee n r (samples L) (baseTime (Local.low F r) n r)
      (Far.priceFee n) (shift J L (i+1)) (plan J L i).error) 40 1 28 := by
  have hn : Grade B n u n 0 1 0 := Grade.cols le_rfl
  have hr : Grade B n u r 0 0 20 := Grade.dim e.rank
  have hh := p.tree e (s:=n) (by omega)
  have hl := p.count n u
  have hv := p.points (u:=u) e.toScale (s:=n+n) (by omega)
  have hw := p.points (u:=u) e.toScale (s:=n) (by omega)
  have hs : Grade B n u (shift J L (i+1)) 1 0 0 := by
    apply Grade.log
    have := e.le; have := p.log
    change 60*(L+4)-(i+1)*(2*(128*J+4))+(128*J+4) ≤ B; omega
  have he : Grade B n u (plan J L i).error 1 0 0 := Grade.log
    (by change 10*(L+4) ≤ B; have := p.log; omega)
  unfold Split.fee downWork Far.priceFee
  estimate (p.all e)

theorem extra :
    Grade B n u (Split.tape n (samples L)+dispatchTime n (128*J)) 40 1 28 := by
  have hn : Grade B n u n 0 1 0 := Grade.cols le_rfl
  have hj : Grade B n u (128*J) 1 0 0 := Grade.log (by have := e.le; have := p.log; omega)
  have hl := p.count n u
  unfold Split.tape dispatchTime
  estimate (p.all e)

theorem width : Grade B n u (buffer r) 1 0 10 := by
  refine ⟨?_⟩
  simp only [pow_one,pow_zero,one_mul]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,← pow_mul]
  exact (ceiling e.hr).trans (Nat.mul_le_mul ((show 16 ≤ B by have := p.min; omega).trans
    (Nat.le_self_pow (by decide) _)) e.rank)

theorem passes (D : ℕ) : Grade B n u (Rounds.factor (depth (n+n)) (samples L)
    (Rapid.bins (n+n)) (L^D)) (D+25) 0 0 := by
  have hh := p.height (u:=u) e.toScale
  have hl := p.count n u
  have hj := p.logs e
  have hD : Grade B n u (L^D) D 0 0 :=
    ⟨by simp only [pow_zero,one_mul,mul_one]; exact Nat.pow_le_pow_left (by have := p.log; omega) _⟩
  unfold Rounds.factor Menu.weight Menu.rate Menu.stretch
  estimate (p.all e)

theorem large_digit (i D : ℕ) :
    Grade B n u (Far.publishFee n
      (Far.digitFee n r (Menu.space (buffer r) (depth (n+n))) (buffer r) (depth (n+n))
        (samples L) (Rapid.bins (n+n)) (L^D)
        (baseTime (Local.low F r) (n+r) r) (baseTime (Local.low F r) n r))
      (digits L) (plan J L i).margin) (D+50) 1 30 := by
  have hn : Grade B n u n 0 1 0 := Grade.cols le_rfl
  have hr : Grade B n u r 0 0 20 := Grade.dim e.rank
  have hs : Grade B n u (n+r+1) 2 1 0 := by
    have hh : Grade B n u (n+n+1) 2 1 0 := by estimate (p.all e)
    exact hh.transit (by have := e.big; omega)
  have ht := p.tree e (s:=n+r) le_rfl
  have hb := p.tree e (s:=n) (by omega)
  have hh := p.height (u:=u) e.toScale
  have hd := p.slots e
  have he := p.margin J i n u
  have hk := p.width e
  have hx := p.points (u:=u) e.toScale (s:=n+n) (by omega)
  have hy := p.points (u:=u) e.toScale (s:=n+r) (by have := e.big; omega)
  have hz := p.points (u:=u) e.toScale (s:=n) (by omega)
  have hf := p.passes e D
  unfold Far.publishFee Copanel.digitCost Far.digitFee Far.initialCost Copanel.fee Far.startCost
    Far.plantFee Menu.space
  estimate (p.all e)

theorem large_tape (k : ℕ) (hk : Grade B n u k 1 0 10) :
    Grade B n u ((digits L+1)*(500*(samples L+1)*(B+1)*n*k+1)) 40 1 28 := by
  have hn : Grade B n u n 0 1 0 := Grade.cols le_rfl
  have hh : Grade B n u B 1 0 0 := Grade.log le_rfl
  have hl := p.count n u
  have hd := p.slots e
  estimate (p.all e)

end Rates
end WLMI.Skin.Long
end

/-! # Time accounts for the outer recursion -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Long
open Function Model LV WLMI.Flag WLMI.Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {n r u J L i s d m j k h l N a b c g t B : ℕ}

def exponent (D i : ℕ) := D+50+i*3
def budget (B u D i : ℕ) := B^exponent D i * u^30
def purse (B n u : ℕ) := n*(B^40*u^28)

theorem paid {x : ℕ} (h : Grade B n u x 40 1 28) : x ≤ purse B n u := by
  simpa only [pow_one,purse] using h.bound

variable {F : Sharp} {W : Spine.Supply} {M : MM.Shapes} {S : MM.Square} {D : ℕ}
namespace Rates
variable (p : Rates F W M S L B)
include p

theorem pos : 0 < B := by have := p.min; omega
theorem enough (hu : 0 < u) (D i : ℕ) : 0 < budget B u D i :=
  Nat.mul_pos (pow_pos p.pos _) (pow_pos hu _)

theorem pay_next (e : Scale n J L) (u D i : ℕ) :
    Tiers.step (128*J) (budget B u D i) ≤ budget B u D (i+1) := by
  have ha : 100000 ≤ B := by have := p.min; omega
  have hb : 128*J+4 ≤ B := by have := p.log; have := e.le; omega
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha (Nat.pow_le_pow_left hb 2))).trans_eq (by
    unfold budget; rw [show exponent D (i+1)=exponent D i+3 by unfold exponent; omega,pow_add]; ring)

theorem sorted (u : ℕ) (D i : ℕ) :
    Local.allowance F W M S L u ≤ budget B u D i ∧ Local.cheap F W M S L u ≤ B^40*u^28 := by
  have hh : (L+4)^32 ≤ B^32 := Nat.pow_le_pow_left (by have := p.log; omega) _
  have hc (k : ℕ) (hk : 33 ≤ k) : Local.speed F W M S * (L+4)^32 ≤ B^k :=
    (Nat.mul_le_mul p.fast hh).trans (by rw [← pow_succ']; exact Nat.pow_le_pow_right p.pos hk)
  unfold Local.allowance budget Local.cheap
  rw [mul_right_comm,mul_right_comm (Local.speed F W M S) (u^28)]
  exact ⟨Nat.mul_le_mul_right _ (hc _ (by unfold exponent; omega)),
    Nat.mul_le_mul_right _ (hc _ (by decide))⟩

variable (e : Region n r u J L)
include e

theorem escrow (D i : ℕ) :
    purse B n u ≤ cut n r u * budget B u D i := by
  have ht : B^40 ≤ B^exponent D i := Nat.pow_le_pow_right p.pos (by unfold exponent; omega)
  exact (Nat.mul_le_mul e.room_cut (Nat.mul_le_mul_right (u^28) ht)).trans_eq (by unfold budget; ring)

theorem covered (D i : ℕ) :
    purse B n u ≤ (cut n r u+1) * budget B u D i :=
  (p.escrow e D i).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem credit (hs : s ≤ n) (D i : ℕ) :
    Local.credit F W M S s L u ≤ (cut n r u+1) * budget B u D i := by
  rw [Nat.succ_mul]
  obtain ⟨ht,hc⟩ := p.sorted u D i
  exact Nat.add_le_add ((Nat.mul_le_mul hs hc).trans (p.escrow e D i)) ht

theorem close (i D : ℕ) :
    Tiers.step L (Local.allowance F W M S L u) ≤ budget B u D i := by
  have hh := p.fast
  have hl : L+4 ≤ B := by have := p.log; omega
  have hc : 100000 ≤ B := by have := p.min; omega
  unfold Tiers.step Local.allowance budget
  apply le_trans (b:=B*B^2*(B*u^30*B^32))
  · gcongr
  · rw [show B*B^2*(B*u^30*B^32) = B^36 * u^30 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p.pos (by unfold exponent; omega))

omit e in
theorem digit_time {x : ℕ} (h : Grade B n u x (D+50) 1 30) (i : ℕ) :
    x ≤ n*(2*budget B u D i) := by
  have hx := h.bound; rw [pow_one] at hx
  exact hx.trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right (u^30) (Nat.pow_le_pow_right p.pos
    (show D+50 ≤ exponent D i by unfold exponent; omega))).trans (Nat.le_mul_of_pos_left _ (by decide))))

end Rates
end WLMI.Skin.Long
end

/-! # One bound for rounded inputs, including every possible projected dimension -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Long
open Function Model LV WLMI.Flag WLMI.Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {n r u J L i s d m j k h l N a b c g t B : ℕ}

open Rapid
variable {F : Sharp} {W : Spine.Supply} {M : MM.Shapes} {S : MM.Square} {D : ℕ}
namespace Rates
variable (p : Rates F W M S L B) (e : Region n r u J L)
include p e
variable (Z : Menu.Stock (samples L) L (L^D)) {v : ℕ}
include Z

def far (ho : ¬ Local.close n r) (hi : i ≤ 100) (v : ℕ) :
    Split.CallBound n r (samples L) (plan J L i) (some (digits L))
      (n*(2*budget B u D v)) (Tiers.risk L 0) (purse B n u) := by
  let I := e.supply Z ho
  let G := Three.gear e.pos
  refine ⟨fun _ => Far.publish (Far.refiner (Local.nearSelect F e.hr e.pos)
    (Local.nearKit F e.hr n) I G e.hr (capacity r)) (digits L) (plan J L i).margin,
    ?_,fun o => ?_⟩
  · together []
  let Q := Local.nearSelect (K:=o.El) F e.hr e.pos
  let T := Local.nearKit (K:=o.El) F e.hr n
  let E := Far.refiner Q T I G e.hr (capacity r)
  have ht := Rounds.tape_le (K:=o.El) I G e.pos I.pos (p.tapeLength e.toScale)
  have hs := paid (p.large_tape e _ (p.width e))
  refine ⟨⟨?_⟩,(Far.digits_tape E (digits L)).trans ?_⟩
  · intro z A w x y τ hz ht ha hw
    exact ((Far.bounded E (e.enough hi) (digits L)).run z A w x y τ hz ht ha hw).loosen
      (p.digit_time (p.large_digit e i D) v) (e.digit I.kn)
  exact (Nat.mul_le_mul_left (digits L+1) (Nat.add_le_add ht le_rfl)).trans hs

def digit (hs : 0 < s) (hn : s ≤ n) (hi : i ≤ 100) (v : ℕ) :
    Split.CallBound s r (samples L) (plan J L i) (some (digits L))
      (s*(2*budget B u D v)) (Tiers.risk L 0) ((cut n r u+1)*budget B u D v) := by
  refine if ht : r ≤ s ∧ ¬ s^10 ≤ r^11 then ?_ else ?_
  · have hf := p.far (e.inside ht.1 hn) Z ht.2 hi v
    exact hf.weaken le_rfl le_rfl ((Nat.mul_le_mul_right _ hn).trans (p.covered e D v))
  have hm : max s r ≤ n := max_le hn e.big
  have he : Local.Size (max s r) r u L := by
    refine ⟨e.hr,le_max_right ..,e.rank,?_,by have := e.top; omega⟩
    rcases le_total r s with ha|ha
    · rw [max_eq_left ha]; exact of_not_not (fun h => ht ⟨ha,h⟩)
    · rw [max_eq_right ha]; exact e.localBase.shape
  have hc := Local.digit_any F W M S he hs (le_max_left ..) (by decide : 0 ≤ 6)
  exact (relax hc (by decide) J i).weaken
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (p.sorted u D v).1)) le_rfl (p.credit e hm D v)

end Rates
end WLMI.Skin.Long
end

/-! # One level of the real-weight algorithm with adaptive choice of calls -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Long
open Function Model LV WLMI.Flag WLMI.Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {n r u J L i s d m j k h l N a b c g t B : ℕ}

open Rapid

def enlarge {P : Policy} {x y : ℕ} (T : Split.Tools K n r l P k J g a b)
    (ht : a ≤ x) (he : b ≤ y) : Split.Tools K n r l P k J g x y :=
  ⟨T.initial,T.plot,T.sew,T.combine.limit ht,
    fun _ _ h => (T.init_ok _ _ h).loosen ht he,
    fun _ _ h => (T.plot_ok _ _ h).loosen ht he,
    fun hz ha hh ht' hd => (T.sew_ok hz ha hh ht' hd).loosen ht he,
    ⟨T.paid.1.trans ht,T.paid.2.1.trans ht,T.paid.2.2.trans ht⟩,T.base.trans ht⟩

variable {F : Sharp} {W : Spine.Supply} {M : MM.Shapes} {S : MM.Square} {D : ℕ}
namespace Rates
variable (p : Rates F W M S L B) (e : Region n r u J L)
include p e

def tools (i : ℕ) :
    Split.Tools K n r (samples L) (plan J L (i+1)) (cut n r u) (128*J)
      (digits L) (purse B n u) (risk J L i) :=
  enlarge (Survey.equipment (Local.nearSelect F e.hr e.pos) (Local.nearKit F e.hr n)
    (Three.gear e.pos) e.room_draw e.cut_le (e.planning (i+1)) e.letters)
    (paid (p.auxiliary e (i+1))) (e.survey.trans (Long.low ..))

mirror_code WLMI.Skin.Long.enlarge
mirror_code WLMI.Skin.Long.Rates.tools

def lift {w : Flag.Range} (hi : i < 100) (hs : s ≤ n)
    (hc : Split.CallBound s r (samples L) (plan J L i) w a b c) (hb : b ≤ risk J L i) :
    Split.CutBound n r (samples L) (plan J L (i+1)) w s
      (purse B n u+a) (2*risk J L i) (c+purse B n u) := by
  have he := hc.lift (fun o => Local.nearKit (K:=o.El) F e.hr n) (by together [])
    (fun o => Far.look (K:=o.El)) (by intro i j he; together [])
    e.pos e.letters (e.bridge hi) hs
  exact he.weaken le_rfl (Nat.add_le_add (paid (p.lifting e i)) le_rfl)
    (by rw [two_mul]; exact Nat.add_le_add ((Local.down_fail e.top).trans (Long.low ..)) hb)
    (Nat.add_le_add le_rfl ((Nat.le_add_right ..).trans (paid (p.extra e))))

variable (Z : Menu.Stock (samples L) L (L^D))
include Z

def adaptive (hi : i < 100) :
    let A := budget B u D i
    Split.Adaptive n r (samples L) (plan J L (i+1)) (digits L)
      (2*purse B n u) (2*A) (2*risk J L i) (Local.optionTape (128*J) (cut n r u) A) := by
  let A := budget B u D i
  have hx : ∀ s, 0 < s → s ≤ n →
      Split.CutBound n r (samples L) (plan J L (i+1)) (some (digits L)) s
        (purse B n u+s*(2*A)) (2*risk J L i) (2*((cut n r u+1)*A)) := by
    intro s hs hn
    have hg := p.lift e hi hn (p.digit e Z hs hn hi.le i) (Long.low ..)
    exact hg.weaken le_rfl le_rfl le_rfl
      (by rw [two_mul]; exact Nat.add_le_add le_rfl (p.covered e D i))
  let packet := Split.adaptive e.pos (show n ≤ 2^(128*J) by have := e.log; omega) hx
  let q := packet.program
  have eq₀ : coherent% q := packet.joint
  have hh := packet.cert
  refine ⟨q,eq₀,fun o => ?_⟩
  obtain ⟨hq,ht⟩ := hh o
  refine ⟨⟨?_⟩,ht⟩
  intro z A w a y ρ hz hr ha hw ho
  exact (hq.run z A w a y ρ hz hr ha hw ho).loosen
    (Nat.add_le_add (by rw [two_mul]; exact Nat.add_le_add le_rfl ((Nat.le_add_left ..).trans (paid (p.extra e)))) le_rfl) le_rfl

end Rates
end WLMI.Skin.Long
end
