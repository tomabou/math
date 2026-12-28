import GMP.Panels.TrialBound
import GMP.Panels.ResidueChoice

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

open UMP.Shell.Chain

/-- Candidate new slots for a restart test. The displayed terminal
need not equal any single virtual column. -/
structure Offers (h : FrozenChart G s t k a) (I R : Type) where
  group : I → h.Group
  step : I → ℕ
  vector : I → SignalSpace n m
  src : R → ↥h.roots

namespace Offers

variable {h} {I R : Type} (o : h.Offers I R) {B : h.Bag} {ε : Bool}

noncomputable def frame : V I R → h.Terminal
  | inl i => h.inlet (o.group i) (o.step i)
  | inr (inl i) => h.outlet (o.group i) (o.step i) (o.vector i)
  | inr (inr z) => h.supply (o.src z).val

noncomputable def weight : V I R → Option (Node n m) → Bit
  | inr (inl i) => h.blend (o.group i) (o.vector i)
  | _ => fun q => if q = none then 1 else 0

noncomputable def candidate : V I R → Option (Node n m) → h.Terminal
  | inr (inl i), q => h.outlet (o.group i) (o.step i) (h.standard (o.group i) q)
  | v,_ => o.frame v

structure Permitted (B : h.Bag) (ε : Bool) : Prop where
  live : ∀ i, h.present (o.group i) (o.step i)
  genuine : ∀ i, h.genuine (o.group i) (o.vector i)
  higher : ∀ i, B.count (o.group i) < o.step i
  fresh : ∀ z, (o.src z).val ∈ B.free
  active : ∀ i q, h.blend (o.group i) (o.vector i) q ≠ 0 →
    h.copy (o.group i) (o.step i) q ∧
    ((o.group i) ∉ B.closed ε → B.live ε (o.group i) (o.step i) q)

variable {o}

theorem Permitted.spread (p : o.Permitted B ε) (x : h.Terminal) (i : V I R) :
    B.table x (o.frame i) = ∑ q, o.weight i q * B.table x (o.candidate i q) := by
  rcases i with i|(i|r)
  · simp [weight,candidate]
  · exact h.spread_line B.reduced x _ (p.genuine i)
  simp [weight,candidate]

variable [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

theorem Permitted.extension (p : o.Permitted B ε)
    (reg : (B.table.submatrix o.frame o.frame).det ≠ 0) :
    ∃ s : h.Sheet I R, s.Extension B ε := by
  obtain ⟨f,active,hit⟩ := Residue.choose reg B.reduced.symmetric p.spread
  let key := fun i => f (.inr (.inl i))
  have ok (i : I) := p.active i (key i) (active (.inr (.inl i)))
  let q : h.Sheet I R := ⟨fun i => ⟨o.group i,o.step i,key i,p.live i,(ok i).1⟩,o.src⟩
  refine ⟨q,?_,p.higher,fun i => (ok i).2,p.fresh⟩
  have eq : (fun i => o.candidate i (f i)) = q.trial := by
    funext i
    rcases i with i|(i|z) <;> rfl
  rw [eq] at hit
  exact hit

theorem Permitted.bound (p : o.Permitted B ε)
    (reg : (B.table.submatrix o.frame o.frame).det ≠ 0) (stop : Sheet.Exhausted B ε) :
    Fintype.card R ≤ 2*(B.closed ε).card := by
  obtain ⟨_,e⟩ := p.extension reg
  exact e.bound stop

end Offers
end GMP.Panels.FrozenChart

