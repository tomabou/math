import NR15.Blank.Depth
import NR15.Root.MdFolioRecord
import NR15.Tier.DcStorm

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby

open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR15.Root NR15.Root.Slice NR15.Root.Weave Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n N H a b i j k m p q s : ℕ}
  {χ ψ : Fin n → Bool} {L U V : Set (Fin n)} {v : Bool} {ζ : Fin n}
  {μ ν : Replace.Packet F} {c d : Upper (Fin n)}

open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable [NeZero n] {ρ φ : Fin n → Fin n} {w : Set (Fin n) → Bool → Prop}
  {l h : ℤ} {α β : Spin.Structure (Fin n)}

variable {e f : Fin n ≃ Fin n} {g : Upper (Fin n)} {τ : Fin n → Fin n}
  {θ : Fin n → Bool} {κ : Replace.Packet F} {r r' r'' t t' t'': ℕ}

open NR15.Flag.Glass

open NR53.Repair.Actual.Middle.Veil NR53.Wedge.Spin.Deferred.Nested.Cut NR15.Reel
variable {x u : ℕ} {gate : Set (Fin n) → Prop}

theorem crossing_axis (ord : Orderly n μ)
    (q : ∃ k < μ.1, ζ ∈ Old.area n μ k ∧ ¬ Disjoint (Old.area n μ k) U) :
    ∃ j ∈ U, ∀ k < μ.1, ζ ∈ Old.area n μ k → ¬ Disjoint (Old.area n μ k) U →
      j ∈ Old.area n μ k := by
  let t := Nat.find q
  obtain ⟨_,a,b⟩ := Nat.find_spec q
  obtain ⟨j,h,r⟩ := Set.not_disjoint_iff.mp b
  refine ⟨j,r,?_⟩
  intro k v o w
  rcases (Nat.find_min' q ⟨v,o,w⟩).eq_or_lt with y|y
  · exact y ▸ h
  exact ((ord.monotone _ _ y v).resolve_right (fun l => Set.disjoint_left.mp l o a)) h

theorem due_any (gate : Set (Fin n) → Prop) :
    due n μ gate ζ ≤ allowance μ ζ.val := by
  rw [← time_all (χ:=fun _ => true)]
  unfold due amount
  refine sum_le_sum (fun k _ => ?_)
  by_cases h : ζ ∈ Old.area n μ k
  · rw [ite_eq_left (show ζ ∈ Old.area n μ k ∧ True from ⟨h,trivial⟩)]
    split <;> omega
  rw [ite_eq_right (mt And.left h)]
  exact Nat.zero_le _

theorem due_le_cross (ord : Orderly n μ)
    (t : amount n μ χ w ζ ≤ x)
    (l : ∀ j ∈ U, allowance μ j.val ≤ u)
    (fresh : ∀ k < μ.1, ζ ∈ Old.area n μ k → Disjoint (Old.area n μ k) U →
      ¬ w (Old.area n μ k) (χ (Old.pin n μ k)) → gate (Old.area n μ k)) :
    due n μ gate ζ ≤ x + u := by
  by_cases h : ∃ k < μ.1, ζ ∈ Old.area n μ k ∧ ¬ Disjoint (Old.area n μ k) U
  · obtain ⟨j,m,cross⟩ := crossing_axis ord h
    have v := l j m
    rw [← time_all (χ:=χ)] at v
    refine le_trans ?_ (Nat.add_le_add t v)
    unfold due amount
    rw [← sum_add_distrib]
    refine sum_le_sum (fun k hk => ?_)
    by_cases y : ζ ∈ Old.area n μ k ∧ ¬ gate (Old.area n μ k)
    · rw [ite_eq_left y]
      by_cases e : w (Old.area n μ k) (χ (Old.pin n μ k))
      · exact le_trans (le_of_eq (ite_eq_left (And.intro y.1 e)).symm) (Nat.le_add_right _ _)
      have b := cross k (mem_range.mp hk) y.1 (fun a => y.2 (fresh _ (mem_range.mp hk) y.1 a e))
      rw [ite_eq_left (And.intro b trivial)]
      exact Nat.le_add_left _ _
    rw [ite_eq_right y]
    exact Nat.zero_le _
  refine le_trans ?_ (t.trans (Nat.le_add_right _ _))
  unfold due amount
  refine sum_le_sum (fun k hk => ?_)
  by_cases y : ζ ∈ Old.area n μ k ∧ ¬ gate (Old.area n μ k)
  · have s : Disjoint (Old.area n μ k) U := by
      by_contra d
      exact h ⟨k,mem_range.mp hk,y.1,d⟩
    have e : w (Old.area n μ k) (χ (Old.pin n μ k)) := by
      by_contra d
      exact y.2 (fresh k (mem_range.mp hk) y.1 s d)
    rw [ite_eq_left y,ite_eq_left (And.intro y.1 e)]
  rw [ite_eq_right y]
  exact Nat.zero_le _

theorem due_from_low (ord : Orderly n μ)
    (y : Low N H x c μ χ t)
    (fresh : ∀ k < μ.1, ζ ∈ Old.area n μ k →
      Pinnacle.skip N H (x+1) χ c (Old.area n μ k) → gate (Old.area n μ k)) :
    due n μ gate ζ ≤ 2*t := by
  rw [two_mul]
  by_cases h : ζ ∈ c.hidden
  · have b := y ζ
    rw [ite_eq_left h] at b
    exact (due_any gate).trans (b.trans (Nat.le_add_right _ _))
  have b := y ζ
  rw [ite_eq_right h] at b
  refine due_le_cross (U:=c.hidden) ord b (fun j q => by
    have v := y j
    rwa [ite_eq_left q] at v) ?_
  intro k q e dis z
  apply fresh k q e
  refine ⟨le_of_not_gt ?_,dis⟩
  intro o
  exact z (.inl (larger o _))

theorem skip_lower (h : U ⊆ L) (y : Pinnacle.skip N H b χ c L) :
    Pinnacle.skip N H b χ c U := by
  refine ⟨le_trans ?_ y.1,y.2.mono_left h⟩
  unfold Cut.mass
  refine sum_le_sum (fun i _ => ?_)
  by_cases q : i ∈ U
  · rw [ite_eq_left q,ite_eq_left (h q)]
  rw [ite_eq_right q]
  exact Nat.zero_le _

end NR15.Flag.Lobby
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby

open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR15.Root NR15.Root.Slice NR15.Root.Weave Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n N H a b i j k m p q s : ℕ}
  {χ ψ : Fin n → Bool} {L U V : Set (Fin n)} {v : Bool} {ζ : Fin n}
  {μ ν : Replace.Packet F} {c d : Upper (Fin n)}

open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable [NeZero n] {ρ φ : Fin n → Fin n} {w : Set (Fin n) → Bool → Prop}
  {l h : ℤ} {α β : Spin.Structure (Fin n)}

variable {e f : Fin n ≃ Fin n} {g : Upper (Fin n)} {τ : Fin n → Fin n}
  {θ : Fin n → Bool} {κ : Replace.Packet F} {r r' r'' t t' t'': ℕ}

open NR15.Flag.Glass

open NR53.Repair.Actual.Middle.Veil NR53.Wedge.Spin.Deferred.Nested.Cut NR15.Reel
variable {x u : ℕ} {gate : Set (Fin n) → Prop}
variable {i₀ : Fin n} {gate₁ : Set (Fin n) → Prop}

/-- Every slot meeting this axis in the expanded stack comes from the upper stack. -/
structure Routes (n : ℕ) [NeZero n] (μ ν : Replace.Packet F) (χ ψ : Fin n → Bool)
    (U : Set (Fin n)) (r : ℕ → ℕ) : Prop where
  inj : Set.InjOn r (range μ.1 : Finset ℕ)
  hits : ∀ k < μ.1, r k < ν.1
  prior : ∀ i ∉ U, ∀ k < ν.1, i ∈ Old.area n ν k → ∃ l < μ.1, r l = k
  pair : ∀ k < μ.1, Weave.Match χ μ k ψ ν (r k)
  duration : ∀ k < μ.1, (ν.2.1.2 (r k)).2.2.2.1 = (μ.2.1.2 k).2.2.2.1

theorem Routes.transfer {r : ℕ → ℕ} (h : Routes n μ ν χ ψ U r)
    (o : i₀ ∉ U)
    (m : ∀ k < μ.1, i₀ ∈ Old.area n μ k →
      gate (Old.area n μ k) → gate₁ (Old.area n ν (r k))) :
    due n ν gate₁ i₀ ≤ due n μ gate i₀ := by
  let g (k : ℕ) := if i₀ ∈ Old.area n ν k ∧ ¬ gate₁ (Old.area n ν k)
    then (ν.2.1.2 k).2.2.2.1.toNat else 0
  have e : due n ν gate₁ i₀ = ∑ k ∈ (range μ.1).image r, g k := by
    symm
    refine sum_subset (fun k hk => ?_) ?_
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (h.hits _ (mem_range.mp hl))
    intro k hk neg
    exact ite_eq_right (fun v => neg (mem_image.mpr
      (let ⟨l,z,a⟩ := h.prior _ o _ (mem_range.mp hk) v.1
       ⟨l,mem_range.mpr z,a⟩)))
  rw [e,sum_image h.inj]
  unfold due
  refine sum_le_sum (fun k hk => ?_)
  have j := mem_range.mp hk
  unfold g
  by_cases a : i₀ ∈ Old.area n ν (r k) ∧ ¬ gate₁ (Old.area n ν (r k))
  · have v : i₀ ∈ Old.area n μ k := by rw [(h.pair k j).area];exact a.1
    have b : ¬ gate (Old.area n μ k) := mt (m k j v) a.2
    rw [ite_eq_left a,ite_eq_left ⟨v,b⟩,h.duration k j]
  rw [ite_eq_right a]
  exact Nat.zero_le _

/-- The two mass thresholds allow for the drift of the pivot sign. -/
def earlier (N H a : ℕ) (χ ψ : Fin n → Bool) (c : Upper (Fin n)) (L : Set (Fin n)) :=
  Pinnacle.skip N H a χ c L ∧ Cut.mass (Slice.sort N H (a+2)) ψ L ≤ N*(a+2)

theorem earlier_down (h : L ⊆ U) (v : earlier N H a χ ψ c U) :
    earlier N H a χ ψ c L := by
  refine ⟨skip_lower h v.1,le_trans ?_ v.2⟩
  unfold Cut.mass
  refine sum_le_sum (fun i _ => ?_)
  by_cases q : i ∈ L
  · rw [ite_eq_left q,ite_eq_left (h q)]
  rw [ite_eq_right q]
  exact Nat.zero_le _

theorem earlier_free (w : d.hidden ⊆ c.hidden) (v : earlier N H a χ ψ c L) :
    Cut.mass (Slice.sort N H (a+2)) ψ L ≤ N*(a+2) ∧ Disjoint L d.hidden :=
  ⟨v.2,v.1.2.mono_right w⟩

theorem Routes.earlier_due {r : ℕ → ℕ} (h : Routes n μ ν χ ψ c.hidden r)
    (o : i₀ ∉ c.hidden) (N H a : ℕ) :
    due n ν (earlier N H a χ ψ c) i₀ ≤ due n μ (Pinnacle.skip N H a χ c) i₀ := by
  refine h.transfer o ?_
  intro k j _ p
  have l := h.pair k j
  refine ⟨by rw [← l.area]; exact p,?_⟩
  refine (l.mass_le (Slice.sort N H (a+2))).trans ?_
  have h₁ : Cut.mass (Slice.sort N H (a+2)) χ (Old.area n μ k) ≤ N*a := p.1
  change _ + 2*N ≤ N*(a+2)
  rw [Nat.mul_add,Nat.mul_comm N 2]
  exact Nat.add_le_add_right h₁ _

theorem Routes.earlier_low {r : ℕ → ℕ} (h : Routes n μ ν χ ψ c.hidden r)
    (o : i₀ ∉ c.hidden) (ord : Orderly n μ) (y : Low N H x c μ χ t) :
    due n ν (earlier N H (x+1) χ ψ c) i₀ ≤ 2*t :=
  (h.earlier_due o _ _ _).trans (due_from_low ord y (fun _ _ _ q => q))

end NR15.Flag.Lobby
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}



open NR15.Root.Weave NR53.Phys NR53.Repair.Actual
variable {s₁ s₀ s' : Fin n → Bool} {g₁ : V} {o : ℕ}


variable [NeZero n] {ν : Replace.Packet F} {x : Grid F}
open Agenda Pack

open NR15.Flag.Lobby
set_option maxHeartbeats 850000 in
theorem Colors.routes
    (t₀ : Colors n₀ x₁ f j B D base Γ κ ω ν Δ s' c ρ π π₀ H u σ)
    (e : ν = n₀.script.refreshed n x) :
    Routes n κ ν (Bands.colors n f) s' c.hidden (displace x₁) := by
  have p := t₀.paint
  have h {k : ℕ} (b : k < κ.1) : k < x₁.total := by rw [p.size];omega
  refine ⟨?_,?_,?_,fun _ a => t₀.above a,?_⟩
  · intro k hk l hl
    exact p.single k (h (mem_range.mp hk)) l (h (mem_range.mp hl))
  · intro k hk
    rw [p.count]
    exact p.finite _ (h hk)
  · intro i y k h₀ hk
    obtain ⟨l,v,rfl⟩ := p.onto k (h₀.trans_eq p.count)
    by_cases a : l < κ.1
    · exact ⟨l,a,rfl⟩
    rw [p.size] at v
    have m : l-κ.1 ∈ range ω.1 := mem_range.mpr (by omega)
    rw [← t₀.maps.files.covered] at m
    obtain ⟨g,_,r⟩ := mem_biUnion.mp m
    exfalso
    apply y
    apply (t₀.maps.sync.hidden _).mpr
    have inside := t₀.maps.base_inside r
    refine ⟨g,@inside i ?_⟩
    rwa [← t₀.zones _ (t₀.base_at r).1,show κ.1+(l-κ.1) = l by omega]
  intro k hk
  have q := Script.flags (s:=n₀.script) (n:=n) (x:=x) (t₀.top hk).1
  change ((n₀.script.refreshed n x).2.1.2 (displace x₁ k)) = _ at q
  rw [e,q]
  exact (t₀.top hk).2.2.2.1

end NR53.Wedge.Spin.Deferred.Nested
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] {N H a b M m t u k : ℕ}
  {r p h : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
variable {B : Base I n} {D : I → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ : Fin n → ℤ}
  {Γ : I → Upper (Fin n)} {U : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : I → FamilyOut F (Fin n)} {l₀ : List I} {base : I → ℕ} {s σ : Fin n → Bool}
  {d c : Upper (Fin n)} {Q : FamilyOut F (Fin n)}
  {W K G : Form F (Fin n → F)} {ν : Replace.Packet F}
  {A₀ E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : List (Fin n)} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)

variable {g f : Part F n} {x : Folio F}

open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {z₁ : Shelf F} {p₁ : Mem ℕ} {r₁ : Fin n → Fin n}
  {m₀ m₁ : Mem ℕ} {y₁ : Grid F} 


variable {d₀ : ℕ} {q q₁ : Mem ℕ}
open NR15.Cedar
open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR53.Branched.Rescan.Period
open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {e' : Fin n ≃ Fin n} {rel₀ rel₁ : Fin n → Fin n → Prop}
  {P₀ : Parent F I n k rel₀} {P₁ : Parent F I n k rel₁}
  {j₀ : ℕ} {log : Binder F} {old : Mem Bool}
open NR15.Root.Solo
variable {task t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {P₃ : Parent F I n k (mates (Branched.layout task))}
  {P₄ : Parent F I n k (mates (Branched.layout t₀))}
  {D₁ : I → Act F n}
variable {stub : TagBase F} {mask : Mem Bool} {M₀ M₁ : ℕ}

open NR53.Recovery.Mid.Fir
variable {active : Mem Bool} {flags : Mem ℕ}

open NR15.Root.Court NR15.Root.Tidy NR15.Root.Thin
variable {S₁ : Set I} {y : Ext F (Fin n → F)}

open NR53.Recovery.Mid.Fir.Fast NR53.Substitute NR53.Substitute.Pool
variable {solver : NR53.Recovery.Book.Solver F} {C : ℕ}

open NR53.Wedge.Spin.Deferred.Circuit
open NR53.Elim
variable {pin : Fin n → Fin n}
local notation "χ₀" => signs g.bits

open NR53.Repair.Actual.Retie

open NR53.Wedge.Spin.Deferred.Nested.Returning
variable {x' y' : Grid F} {q₀ : ℕ}
attribute [local instance] nonempty_world

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {k₁ m₂ : ℕ}
  {R₁ : Parent F I₀ n k₁ rel₁} {D₂ : I₀ → Act F n} {book₀ : Binder F}
  {moved : Upper (Fin n)} {leg : Branched.Layout p S n}
  {η : Fin n → ℤ} {echo : Flip.Board F} {z : Part F n}

open NR53.Branched.Reduce

open NR15.Flag.Lobby
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable (ans : Shown P₀ D j₀ g f z base log stub mask Δ x' y' Y)
include ans

theorem Shown.routes (w : Bands.colors n g.lit = g.bits) :
    Routes n g.chart z.chart g.bits z.bits g.shape.hidden
      (Agenda.displace (dossier n g.z f.z log stub mask).orders) := by
  rw [← w]
  exact ans.colors.routes ans.reference

theorem Shown.earlier_due (w : Bands.colors n g.lit = g.bits)
    {i : Fin n} (o : i ∉ g.shape.hidden) (N H a : ℕ) :
    due n z.chart (earlier N H a g.bits z.bits g.shape) i ≤
      due n g.chart (NR53.Repair.Actual.Middle.Veil.Pinnacle.skip N H a g.bits g.shape) i :=
  (ans.routes w).earlier_due o _ _ _

theorem Shown.earlier_low
    (v : Stowed g N H a b M) {x : ℕ}
    (l : Low N H x g.shape g.chart g.bits t)
    {i : Fin n} (o : i ∉ g.shape.hidden) :
    due n z.chart (earlier N H (x+1) g.bits z.bits g.shape) i ≤ 2*t :=
  (ans.routes v.tint).earlier_low o v.bound.toRaw.ordered l

end NR15.Root.Cargo
end
