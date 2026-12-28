import GMP.Contact.Marks
import GMP.Common.Exterior
import GMP.Local.Transpose

/-!
# When the maximal-shell guard can suppress a contact

At node positions outside all maximal shells the two orientations
cannot share an active block. This also covers a free unit row.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

namespace Named

variable {h}

def Region (h : FrozenChart G s t k a) (i : ℕ) (x : Node n m) :=
  if i = 0 then h.major x ∧ h.ExteriorPosition x else num (t.block x) = i

theorem region (r : h.Named c₁ v₁) (nz : h.ordinarySignal c₁ x ≠ 0) :
    Region h v₁.1 x := by
  obtain ⟨q,eq,_,hit⟩ := h.signal_now nz
  cases r with
  | src z =>
    cases eq
    change atom (unitRow m (2*m+n) z) x ≠ 0 at hit
    obtain rfl : unitRow m (2*m+n) z = x := by simpa [atom] using hit
    exact ⟨trivial,fun i hi => h.outside_source hi z⟩
  | input g j live =>
    cases eq
    change atom (h.first g) x ≠ 0 at hit
    obtain rfl : h.first g = x := by simpa [atom] using hit
    rcases g with J|p
    · rw [Region,pin,ite_eq_right (h.id_pos J).ne']
      exact congrArg num (h.isBlock (h.peak J)).1
    exact ⟨trivial,fun i hi => h.outside_pair p hi false⟩
  | output d b =>
    cases eq
    have area := h.encoding_scope (b := b) (x := x) d.exit hit
    rcases g : d.group with J|p <;> rw [g,zoneOf] at area
    · rw [Region,pin,ite_eq_right (h.id_pos J).ne']
      exact congrArg num ((h.mem_top (h.peak J)).mp area).1
    subst x
    exact ⟨trivial,fun i hi => h.outside_pair p hi true⟩

theorem same_block (r : h.Named c₁ v₁) (r' : h.Named c₂ v₂)
    (a : h.ordinarySignal c₁ x ≠ 0) (b : h.ordinarySignal c₂ y ≠ 0)
    (same : Contact.common v₁ v₂ = true) :
    t.block x = t.block y := by
  obtain ⟨left,e⟩ : v₁.1 ≠ 0 ∧ v₁.1 = v₂.1 := by
    simpa only [Contact.common,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_false_iff_not,decide_eq_true_eq] using same
  have l := r.region a
  have u := r'.region b
  rw [Region,ite_eq_right left] at l
  rw [Region,← e,ite_eq_right left] at u
  exact Names.injective (l.trans u.symm)

theorem apart (r : h.Named c₁ v₁) (r' : h.Named c₂ v₂)
    (a : h.ordinarySignal c₁ x ≠ 0) (b : h.ordinarySignal c₂ y ≠ 0)
    (diff : Contact.common v₁ v₂ = false)
    (opp : (config G.matrix s).base x ≠ (config G.matrix s).base y) :
    t.block x ≠ t.block y := by
  intro eq
  have l := r.region a
  have u := r'.region b
  unfold Region at l u
  split at l
  · exact opp (congrArg _ (Bag.separate_real l.1 l.2 opp eq))
  next ne =>
    split at u
    · exact opp.symm (congrArg _ (Bag.separate_real u.1 u.2 opp.symm eq.symm))
    have e := l.symm.trans ((congrArg num eq).trans u)
    have yes : Contact.common v₁ v₂ = true := by
      rw [Contact.common,Bool.and_eq_true,Bool.not_eq_true',
        decide_eq_false_iff_not,decide_eq_true_eq]
      exact ⟨ne,e⟩
    exact Bool.false_ne_true (diff.symm.trans yes)

end Named
end GMP.Panels.FrozenChart

/-!
# Factoring a contact through the original binary matrix
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

open Matrix

noncomputable def rawProduct (c₁ c₂ : h.Terminal) :=
  h.stencil c₁ ⬝ᵥ h.K0 *ᵥ h.stencil c₂

theorem factor_raw (c₁ c₂ : h.Terminal) :
    h.rawProduct c₁ c₂ =
      ∑ y, h.ordinarySignal c₂ y * ∑ x, h.ordinarySignal c₁ x *
        ∑ i, h.spoke x i * glyph (h.code y) i := by
  rw [rawProduct,dotProduct_mulVec]
  change ∑ i, (∑ j, h.stencil c₁ j * h.K0 j i) * h.stencil c₂ i = _
  simp only [h.spoke_apply]
  simp only [stencil,coefficients,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  ac_rfl

namespace Named

variable {h}

theorem distant_entry (r : h.Named c₁ v₁) (r' : h.Named c₂ v₂)
    (a : h.ordinarySignal c₁ x ≠ 0) (b : h.ordinarySignal c₂ y ≠ 0)
    (diff : Contact.common v₁ v₂ = false) :
    h.distant x y = ∑ i, h.spoke x i * glyph (h.code y) i := by
  rw [distant]
  split
  · next sep => exact h.spoke_sound sep
  next same =>
    symm
    apply sum_eq_zero
    intro i _
    by_contra hit
    have sep := Bag.spoke_side (left_ne_zero_of_mul hit)
    have eq := h.physical.side y i (glyph_uses (right_ne_zero_of_mul hit))
    exact same (r.apart r' a b diff (fun e => sep (e.trans eq.symm)))

theorem shared_zero (r : h.Named c₁ v₁) (r' : h.Named c₂ v₂)
    (same : Contact.common v₁ v₂ = true) :
    (∑ y, h.ordinarySignal c₂ y * h.audible c₁ y) = 0 := by
  apply sum_eq_zero
  intro y _
  by_cases z : h.ordinarySignal c₂ y = 0
  · exact mul_eq_zero_of_left z _
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro x _
  by_cases w : h.ordinarySignal c₁ x = 0
  · exact mul_eq_zero_of_left w _
  rw [distant,ite_eq_right (not_ne_iff.mpr (r.same_block r' w z same)),mul_zero]

theorem unshared_raw (r : h.Named c₁ v₁) (r' : h.Named c₂ v₂)
    (diff : Contact.common v₁ v₂ = false) :
    (∑ y, h.ordinarySignal c₂ y * h.audible c₁ y) = h.rawProduct c₁ c₂ := by
  rw [h.factor_raw]
  refine sum_congr rfl fun y _ => ?_
  by_cases z : h.ordinarySignal c₂ y = 0
  · rw [z,zero_mul,zero_mul]
  apply congrArg (h.ordinarySignal c₂ y * ·)
  refine sum_congr rfl fun x _ => ?_
  by_cases w : h.ordinarySignal c₁ x = 0
  · rw [w,zero_mul,zero_mul]
  rw [r.distant_entry r' w z diff]

end Named
end GMP.Panels.FrozenChart

/-!
# An entry from four underlying interval probes

Numerical name zero reads as zero. The two probes on either side
may coincide or have empty names. Bilinearity automatically deals
with cancellation.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

open Matrix

theorem primary_contact (T : Tree.Chart G s R) (x : h.Primary i) (y : h.Primary j) :
    (Probe.probe (R,i,j)).1 = unitOf i ⬝ᵥ h.K0 *ᵥ unitOf j := by
  rw [Probe.probe_val]
  have nil : (@unitOf n m 0) = 0 := funext unitOf_zero
  rcases x with rfl | ⟨x,rfl,_⟩
  · rw [T.null,Intervals.blank_symmetric,nil,zero_dotProduct]
  rcases y with rfl | ⟨y,rfl,_⟩
  · rw [T.null,Intervals.symmetric_blank,nil,mulVec_zero,dotProduct_zero]
  rw [show unitOf (num x) = atom x from funext (unitOf_name x),
    show unitOf (num y) = atom y from funext (unitOf_name y),
    test_atom,mulVec,dotProduct_comm,test_atom]
  exact (Intervals.chart_bit T h.hs x y).symm

theorem shows_contact (T : Tree.Chart G s R) (l : h.Shows p₁ C) (r : h.Shows p₂ E) :
    (Probe.contact (R,p₁,p₂)).1 = C ⬝ᵥ h.K0 *ᵥ E := by
  simp only [Probe.contact,combine_val,Cost.fadd,h.primary_contact T l.left r.left,
    h.primary_contact T l.left r.right,h.primary_contact T l.right r.left,
    h.primary_contact T l.right r.right,l.value,r.value,readUnits,mulVec_add,
    add_dotProduct,dotProduct_add]
  ac_rfl

namespace Named
variable {h}

theorem joined (l : h.Named c₁ v₁) (r : h.Named c₂ v₂)
    (tie : h.age c₁ + h.age c₂ = 2*k+1) :
    joinAt (v₁,v₂,h.rawProduct c₁ c₂) = h.plate c₁ c₂ := by
  simp only [joinAt]
  by_cases a : Contact.late v₁ = true
  · rw [ite_eq_left a]
    exact (l.private_entry r a).symm
  rw [ite_eq_right a]
  by_cases b : Contact.late v₂ = true
  · rw [ite_eq_left b,h.swap_contact]
    exact (r.private_entry l b).symm
  rw [ite_eq_right b]
  obtain ⟨_,rfl,first⟩ := l.early (Bool.eq_false_iff.mpr a)
  obtain ⟨_,rfl,second⟩ := r.early (Bool.eq_false_iff.mpr b)
  rw [h.now_plate first second tie]
  split
  · next same => exact (l.shared_zero r same).symm
  next ne => exact (l.unshared_raw r (Bool.eq_false_iff.mpr ne)).symm

end Named
end GMP.Panels.FrozenChart
