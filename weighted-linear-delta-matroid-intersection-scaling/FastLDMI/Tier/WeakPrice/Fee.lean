import FastLDMI.Tier.WeakPrice.Restrict

/-! # Exact decomposition of the adjusted charge after sealing -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}


def fee (c : V → Prop) (P : Book V K) (J : Finset V) :=
  cost P.pay (within c J) - cost P.offset (within c univ)

theorem fee_total (c : V → Prop) (P : Book V K) (J : Finset V) :
    fee c P J + fee (also c) P J = charges P J := by
  have x := split_cost c P.pay J
  have y := split_cost c P.offset univ
  unfold fee charges cost at *
  omega

theorem closed_trim (a : Closed g c) : PartOf g All c :=
  ⟨fun _ _ => trivial,fun _ _ _ _ e => (a e).mp⟩

theorem sheet_group (v : Cache P Y All x L) : Grouped x.m L :=
  fun i j n => v.block i j trivial trivial n

theorem full_tile (v : Cache P Y All x L) (a : Closed x.m c)
    (s : Span c e) : (P.tile e x.q L).Ordinary := by
  have u := (v.trim (closed_trim a)).toSheet
  obtain ⟨k,b⟩ := u.heads s
  have h := Table.ordinary_join (fun i => (u.children s (b := k) b i).toOrdinary)
  rwa [u.merge s] at h

theorem cut_legal (v : Cache P Y All x L) (a : Closed x.m c)
    (s : Span c e) (j : P.paired id J) :
    (P.tile e x.q L).legal (pull e J) := by
  intro i t
  obtain ⟨k,l,b,m⟩ := j (e i) ((mem_pull ..).mp t)
  change k = P.mate (e i) at b
  have r : c k := (a (show x.m (e i) = x.m k by rw [b,v.same trivial])).mp (s.mem _)
  obtain ⟨w,u⟩ := s.fill _ r
  exact ⟨w,(mem_pull ..).mpr (u.symm ▸ l),u.trans b,fun d => m ((congrArg e d).trans u)⟩

theorem cut_fee (s : Span c e) (q : V → ℤ) (J : Finset V) :
    (P.tile e q L).fee (pull e J) = fee c P J := by
  have a := cost_block s P.offset univ
  rw [show pull e univ = univ by ext; simp] at a
  rw [fee,←cost_block s,←a]
  rfl

theorem allowed_even (v : Cache P Y All x L) (a : Closed x.m c)
    (j : P.paired id J) (k : Shows (part (lift c) L * graph (within c J) 0) D) :
    cost x.q D ≤ fee c P J ∧ D.card % 2 = 0 := by
  classical
  have s := Span.subtype c
  have u := full_tile v a s
  have y := cut_legal v a s j
  have z := within_block s k
  have t := u.estimate y z
  have r := u.even y _ z
  rw [cut_fee s,show (P.tile (Subtype.val : Subtype c → V) x.q L).q = x.q ∘ Subtype.val from rfl,cost_block s,within_fixed (chart_inside (within_scope c J) k)] at t
  rw [card_block s,within_fixed (chart_inside (within_scope c J) k)] at r
  exact ⟨t,r⟩

end
end FastLDMI.Tier.WeakPrice
