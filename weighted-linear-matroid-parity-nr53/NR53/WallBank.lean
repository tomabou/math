import NR53.WallKit

/-! Filtering an increasing interval preserves the exact order, including
the index returned by a subsequent scalar reverse map. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}
open Ordinary.HI.Capture
variable {X : Type} {ι : Type*} {U : ι → ℝ}
  {w : Atlas F}
local notation "Λ" => Node n r N ⊕ Node n r N
local notation "Γ" => ShellGroup s Z t a

section

def seqOf (a : Ids) := List.ofFn (fun i : Fin a.1 => a.2 i.val)
def inverse (a : Ids) := Refine.last a.2 a.1

variable {i j : ℕ} {f : ℕ → Bool} {Y : Type} {l : List Y}
    {id₀ : Y → ℕ} {g : Ids} {loc : Y → ℕ}

theorem increasing (f : ℕ → Bool) (n i j : ℕ)
    (a : i < j) (b : j < (enumerate f n).1) :
    (enumerate f n).2 i < (enumerate f n).2 j := by
  induction n with
  | zero => change j < 0 at b;omega
  | succ n ih =>
    change j < (if f n then pushId n (enumerate f n) else enumerate f n).1 at b
    change (if f n then pushId n (enumerate f n) else enumerate f n).2 i <
      (if f n then pushId n (enumerate f n) else enumerate f n).2 j
    split_ifs at b ⊢
    · change j < (enumerate f n).1+1 at b
      have e : i < (enumerate f n).1 := by omega
      simp only [pushId,store_other _ _ e.ne]
      rcases (Nat.le_of_lt_succ b).eq_or_lt with h|h
      · rw [h,store_same];exact ((enumerate_spec f n).valid i e).1
      · rw [store_other _ _ h.ne];exact ih h
    · exact ih b

theorem ordered (f : ℕ → Bool) (n : ℕ) :
    (seqOf (enumerate f n)).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj a
  simp only [seqOf,List.getElem_ofFn]
  exact increasing _ _ _ _ a (by simpa [seqOf] using hj)

theorem selected_iff (j : ℕ) :
    j ∈ seqOf (enumerate f n) ↔ j < n ∧ f j = true := by
  rw [seqOf,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact (enumerate_spec f n).valid _ i.isLt
  · rintro ⟨h,w⟩
    obtain ⟨i,p,q⟩ := (enumerate_spec f n).all j h w
    exact ⟨⟨i,p⟩,q⟩

theorem ordered_eq (w : (l.map id₀).Pairwise (· < ·))
    (locate : ∀ j, (j < n ∧ f j = true) ↔ ∃ y ∈ l, id₀ y = j) :
    seqOf (enumerate f n) = l.map id₀ := by
  apply List.Pairwise.eq_of_mem_iff (ordered _ _) w
  intro j
  rw [selected_iff,locate,List.mem_map]

theorem count_seq (e : seqOf g = l.map id₀) : l.length = g.1 := by
  simpa [seqOf] using congrArg List.length e.symm

theorem rank_at (e : seqOf g = l.map id₀) (j : ℕ) (u : j < l.length) :
    g.2 j = id₀ l[j] := by
  have e₀ : j < (seqOf g).length := by rw [e,List.length_map];exact u
  have h := List.getElem_of_eq e e₀
  simpa [seqOf] using h

theorem at_loc (e : seqOf g = l.map id₀) (a : Listing loc l) (y : Y) :
    g.2 (loc y) = id₀ y := by
  obtain ⟨u,k⟩ := a.pos y
  rw [rank_at e _ u,k]

theorem inverse_eq (u : j < (enumerate f n).1) :
    inverse (enumerate f n) ((enumerate f n).2 j) = j := by
  obtain ⟨h,e⟩ := Refine.last_mem (enumerate f n).2 u
  exact (enumerate_spec f n).inject _ h _ u e

theorem inverse_at (e : seqOf (enumerate f n) = l.map id₀)
    (a : Listing loc l) (y : Y) :
    inverse (enumerate f n) (id₀ y) = loc y := by
  rw [← at_loc e a]
  exact inverse_eq ((a.lt y).trans_le (count_seq e).le)

end

/-! Uniform scalar readers for a physical item. All index arithmetic
and the construction of the two sparse handles are included. -/
section
variable {z : X → Item F} {a₀ b₀ i j : X → ℕ} {g : X → Atlas F}
    {p : X → Address} {b₁ : X → Bool}

theorem fixed_fromStart (h : Fixed F z) :
    Fixed F (fun i => fromStart (z i)) :=
  h.fst.fst.inc h.snd.fst.snd.snd.fst

theorem fixed_outBit (h : Fixed F z) :
    Fixed F (fun i => outBit (z i)) :=
  ((h.snd.fst.snd.snd.fst.rem (.num 2)).eq h.fst.snd).by_test (.num 1) (.num 0)

theorem fixed_endLevel (u : Fixed F a₀) (h : Fixed F z) :
    Fixed F (fun i => endLevel (a₀ i) (z i)) :=
  (((Fixed.num 2).times u).inc (.num 1)).dec (fixed_fromStart h)

theorem fixed_includeAt (u : Fixed F a₀) (l : Fixed F j) (h : Fixed F z) :
    Fixed F (fun i => includeAt (a₀ i) (j i) (z i)) :=
  ((((fixed_endLevel u h).inc (fixed_outBit h)).rem (.num 2)).eq (.num 1)).both
    ((fixed_min (fixed_endLevel u h) ((fixed_fromStart h).inc (.num 1))).eq l)

theorem fixed_showEnd (m : Fixed F g) (u : Fixed F a₀) (h : Fixed F z) (l : Fixed F b₁) :
    Fixed F (fun i => showEnd (g i) (a₀ i) (z i) (b₁ i)) := by
  have j := (fixed_fromStart h).inc (.num 1)
  have t := (((Fixed.num 2).times u).inc (.num 1)).dec h.fst.fst
  have a := ((Fixed.bit false).pair h.snd.fst).pair
    (fixed_restrict m t ((Fixed.num 1).dec h.fst.snd) h.snd.snd.fst)
  have b := ((Fixed.bit true).pair ((Fixed.bit false).pair h.snd.fst.snd)).pair
    (fixed_restrict m j (fixed_outBit h) h.snd.snd.snd)
  exact ((fixed_endLevel u h).atMost j).by_test (l.branch b a) (l.branch a b)

theorem fixed_basePoint {c : X → F} (h : Fixed F p) (u : Fixed F c) :
    Fixed F (fun i => basePoint (p i) (c i)) :=
  (h.pair u).pair (h.pair (.lit 0))

theorem fixed_sourceEnd (m : Fixed F g) (u : Fixed F i) (l : Fixed F j) :
    Fixed F (fun x => sourceEnd (g x) (i x) (j x)) :=
  ((Fixed.bit false).pair fixed_zeroTag).pair (fixed_restrict m (.num 0) (.num 1)
    (fixed_basePoint ((Fixed.bit true).pair (((Fixed.num 2).times u).inc l)) (.lit 1)))

end

/-! A bank may contain unused entries. Enumeration charges the full
allocated interval for each tier, including the two middle endpoints. -/
abbrev Bank (F : Type) := (ℕ × Mem Bool) × Mem (Item F)
abbrev Source := ℕ × Mem Bool
def roots (s : Source) := enumerate s.2 s.1

def approved (v : Bank F) (a j i : ℕ) :=
  v.1.2 i && includeAt a j (v.2 i)

def paired (v : Bank F) (a j i : ℕ) :=
  approved v a (j+1) (i/2) && (decide (j = a) || decide (i%2 = 0))

def upperIds (v : Bank F) (a j : ℕ) :=
  enumerate (paired v a j) (2*v.1.1)

def midIds (v : Bank F) (a : ℕ) :=
  enumerate (approved v a (a+1)) v.1.1

def mateIds (mid : Ids) (inv : Mem ℕ) : ListData :=
  (mid.1,tab (0,0) mid.1 (fun i => (inv (2*mid.2 i),inv (2*mid.2 i+1))))

def targets (v : Bank F) (a : ℕ) :=
  mateIds (midIds v a) (inverse (upperIds v a a))

def nilEnd (F : Type) [Field F] : EndData F :=
  ((false,zeroTag),basePoint (false,0) 0)

def unitStripe (w : Atlas F) (n : ℕ) (ids : Ids) : Stripe F :=
  (ids.1,tab (nilEnd F,nilEnd F) ids.1 (fun i => (sourceEnd w n (ids.2 i),nilEnd F)))

def makeEnds (w : Atlas F) (v : Bank F) (a b : ℕ) :=
  let z := v.2 (b/2)
  (showEnd w a z false,showEnd w a z (decide (b%2 = 0)))

def upperStripe (w : Atlas F) (v : Bank F) (a : ℕ) (ids : Ids) : Stripe F :=
  (ids.1,tab (nilEnd F,nilEnd F) ids.1 (fun i => makeEnds w v a (ids.2 i)))

def sheets (w : Atlas F) (v : Bank F) (a : ℕ) :=
  tab (0,fun _ => (nilEnd F,nilEnd F)) (a+1)
    (fun j => upperStripe w v a (upperIds v a j))

def kit (w : Atlas F) (v : Bank F) (a n : ℕ) (s : Source) : Kit F :=
  (((a+1,w),tab (unitStripe w n (roots s)) (a+2)
      (fun j => if j = 0 then unitStripe w n (roots s) else sheets w v a (j-1))),
    targets v a,inverse (roots s))

end NR53.Ladder.Wall
