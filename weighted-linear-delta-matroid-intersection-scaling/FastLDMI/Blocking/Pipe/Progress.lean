import FastLDMI.Blocking.Pipe.Simulation

/-! A call covering the last signal must report it. A strict prefix of such a call cannot do so. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

variable {root : Tower I A S} {child : Tower I O Y}
    {u v : Y} {w : Bool} {kind : Bill I}

variable {tr : Pure I O Y} {eng : Engine I O Y} {k : ℕ}
    {rem old news : List A} {tail : List O} {δ γ ρ : Bill I}

theorem Covers.hit (lo : Covers tr eng L cap k)
    (z : tr u ys win a) (h : win = true)
    (f : ∃ tl, zs = ys ++ tl) (C : Finset I) :
    ∃ v b n, eng u zs C v true b n ∧ a.columns ⊆ b.columns ∧ b.gas L C ≤ a.gas L C + slack L cap k := by
  rcases lo z (Fits.extended h f) C with ⟨_,_,g⟩|⟨_,_,_,out,_,_,e,_,_,m,_⟩
  · exact g
  obtain ⟨tl,eq⟩ := f
  have p := congrArg List.length e
  rw [eq,List.length_append,List.length_append] at p
  exact False.elim (m h (List.length_eq_zero_iff.mp (by omega)))

theorem Covers.resume (lo : Covers tr eng L cap k)
    (z : tr u ys win a) (e : ys = zs ++ tail)
    (m : win = true → tail ≠ []) (C : Finset I) :
    ∃ v b n d, eng u zs C v false b n ∧ a = b.join d ∧ tr v tail win d ∧ (tail = [] → d = .empty) := by
  rcases lo z (.inl ⟨tail,e⟩) C with ⟨w,⟨tl,f⟩,_⟩|⟨v,b,n,out,d,g,eq,h,l,_,i⟩
  · have p := congrArg List.length f
    rw [e,List.length_append,List.length_append] at p
    exact False.elim (m w (List.length_eq_zero_iff.mp (by omega)))
  obtain rfl : tail = out := List.append_cancel_left (e.symm.trans eq)
  exact ⟨v,b,n,d,g,h,l,i⟩

theorem Covers.last (lo : Covers tr eng L cap k)
    (q : Burst p L cap C s us t vs zs hard δ)
    (z : tr u ys win b) (h : Finish xs us ys zs win) (inside : a.columns ⊆ δ.columns) :
    Detected (Push L cap p eng) L cap (k+1) (s,u) xs us win (a.join b) C := by
  obtain ⟨w,f,y⟩ := h
  obtain ⟨_,_,_,n,o,r⟩ := lo.hit z w y (δ.stock C)
  refine ⟨w,f,_,_,_,.win q n,union_subset_union inside o,?_⟩
  have f := q.range.2
  rw [Bill.gas_join,Bill.comm a,Bill.gas_join]
  have m : b.gas L (δ.stock C) ≤ b.gas L C := by
    unfold Bill.gas
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (card_le_card (sdiff_subset_sdiff (Subset.refl _) subset_union_left)) _)) _
  unfold slack at r ⊢
  rw [Nat.add_mul,Nat.one_mul]
  omega

end FastLDMI.Blocking.Route.Pipe.Spool
