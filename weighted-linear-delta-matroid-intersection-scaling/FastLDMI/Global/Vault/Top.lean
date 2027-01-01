import FastLDMI.Global.Vault.Height

/-! # The meter controls the total height, including small components -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Vault
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}


open Meter

theorem line_le (u : Live P ⟨C,h,q,t⟩) (p : i ∈ C) :
    (Path.line i C h t).length ≤ C.card := by
  induction t generalizing C h q with
  | point | pair => exact Nat.zero_le _
  | fork l φ x a ih =>
    obtain ⟨_,g⟩ := live_surface u
    obtain ⟨w,r⟩ := u.child (source g p)
    rw [Path.line,List.length_cons]
    exact Nat.succ_le_of_lt ((ih _ w (mem_part.mpr ⟨p,rfl⟩)).trans_lt r)

theorem metered (u : Live P ⟨C,h,q,t⟩) (p : i ∈ C) :
    ((Path.line i C h t).length : ℤ) ≤ rank C (single h t) i N.succ + N := by
  induction t generalizing C h q with
  | point | pair => exact add_nonneg (rank_nonneg ..) (Int.ofNat_nonneg _)
  | fork l φ x a ih =>
    by_cases t : N.succ ≤ C.card
    · obtain ⟨_,g⟩ := live_surface u
      have v := ih _ (u.child (source g p)).1 (mem_part.mpr ⟨p,rfl⟩)
      have r := rank_group (Store.mk x a) p N.succ (Nat.succ_pos _)
      change rank (part C x.m (x.m i)) (single (x.m i) (a (x.m i))) i _ = _ at r
      rw [r] at v
      rw [Path.line,List.length_cons,rank_extend (Nat.succ_pos _) t (le_max_left ..)
        (lift_fork C h l φ x a) p]
      have z : 0 < l := by
        obtain ⟨_,u⟩ := u
        change Real P _ _ _ _ (.fork l φ x a) at u
        cases u with | fork f => exact f.positive
      unfold part at v
      unfold Meter.group
      omega
    have k := line_le u p
    have r := rank_nonneg C (single h (.fork l φ x a)) i N.succ
    omega

theorem total_depth (w : Forest P (inside E) T L) (z : Meter.Cap N E T H) (p : i ∈ E) :
    (Path.path E T i).length ≤ H + N := by
  have m := metered (N:=N) (P:=P) (C:=part E T.m (T.m i))
    (h:=T.m i) (q:=T.q) (t:=T.nodes (T.m i))
    ⟨_,child_real w.stored (source w.toSurface p)⟩ (mem_part.mpr ⟨p,rfl⟩)
  change ((Path.path E T i).length : ℤ) ≤
    rank (Meter.group E T.m (T.m i)) (single (T.m i) (T.nodes (T.m i))) i _ + N at m
  rw [rank_group T p _ (Nat.succ_pos _)] at m
  have y := z i p
  unfold Meter.above at y
  omega

theorem depth_bound (w : Forest P (inside E) T L) (z : Meter.Cap N E T H)
    (r : Member E T A) : depth A ≤ H + N := by
  obtain ⟨j,p,r⟩ := r
  have b : depth (family E T.m T.q T.nodes j) ≤ H+N := by
    refine Finset.sup_le fun i u => ?_
    obtain ⟨t,v⟩ := mem_part.mp u
    have g := total_depth w z t
    unfold Path.path at g
    rw [v] at g
    exact g
  suffices ∀ B₁ : Node V K, Within A B₁ → depth A ≤ depth B₁ from (this _ r).trans b
  clear b r
  intro B₁ t
  induction t with
  | self => rfl
  | fork s y ih => exact ih.trans (depth_child s).le

end
end FastLDMI.Global.Vault
