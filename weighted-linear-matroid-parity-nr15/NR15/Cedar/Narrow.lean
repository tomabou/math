import NR15.Cedar.Match

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Roll NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched NR53.Branched.Refill NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Refill.File F} {a : Fin n → Fin n} {p : Fin n → ℤ}
  {S : Set (Fin n)} {hh : Fin n → Pile F} {d : Plate F n}
  {u v : Pile F}
variable {a₀ a₁ : Entry F} {q q' : List (Entry F)}
open NR15.Vote

open NR53.Wedge.Spin
variable {θ : Bool} {α : Spin.Structure (Fin n)} {π σ : Fin n → ℤ} {P : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {x' : Refill.File F}
open NR53.Branched.Restitch
variable {e : Fin m ↪ Fin n} {G : Set (Fin n)} {ρ : ℕ → Fin n → ℕ}

theorem bounded [NeZero n] (a : Taped (Refill.tag x n).Known θ k α π p σ P A)
    (f : (Refill.tag x n).Fresh k α.zone) (y : ∀ i ∈ α.zone, π i = x.table.2 i.val)
    (q : θ = true) (u : k ≤ t) (d : t < k+α.nodes) : Narrow x n t := by
  induction a with
  | void => simp [Spin.Structure.nodes] at d;omega
  | pair => simp [Spin.Structure.nodes] at d;omega
  | @merge o a b _ _ _ _ _ _ _ c _ z i j =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at d
    rcases lt_or_ge t (o+a.nodes) with h|h
    · exact i (f.sub Set.subset_union_left) (fun i g => y i (.inl g)) u h
    exact j (f.next z c.span) (fun i g => y i (.inr g)) h d
  | @raise o a _ p _ _ _ l j v _ _ c _ held _ _ _ _ range _ g ih =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at d
    rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|e
    · intro k p₀ i m nz
      have h : k = j := Fin.ext (p₀.symm.trans g.pin)
      subst k
      have r : x.vectors (o+a.nodes) i.val = v i :=
        (rectangle_in x.vectors g.valid i.isLt).symm.trans (congrFun g.row i)
      have h := Old.previous c f y
      rw [h _ ((g.area i).mp m),h _ held,show (x.flags (o+a.nodes)).2.2.2.1 = l from g.time]
      exact range q i (r ▸ nz)
    exact ih f y u e
  | adjust _ _ h ih => exact ih f (fun i e => (h _ e).1.trans (y _ e)) u d

theorem Twin.narrow [NeZero n] (h : Twin n x x') (q : k < x.count) (c : Narrow x n k) :
    Narrow x' n k := by
  intro j t i e b
  obtain ⟨m,g⟩ := h.facts q
  have z := h.sync q.le
  rw [← z.price _ (Set.mem_univ _),← z.price _ (Set.mem_univ _),← m.len]
  exact c _ ((m.pin j).mpr t) _ ((m.area i).mp e) ((g _ e).symm ▸ b)

theorem copy_twin (a : Sorted n x.tape) (b : Legal n x.tape) (q : x'.tape = x.tape)
    (u : x'.table = x.table) : Twin n x x' := by
  apply twin a b (by rwa [q]) (by rwa [q])
  · change Agree n x.tape x'.tape x.tape.1 x'.tape.1
    rw [q];exact fun _ => rfl
  intro i
  rw [u]


end NR15.Cedar
