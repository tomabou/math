import NR53.WideLabRequestPair
import NR53.WideLabBoardMarkers
import NR53.WideLabTrialQuestion
import NR53.WideLabTrialStrict

/-! The auxiliary contact axes over a virtual block use the current entrance axis of that block. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q i : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack
open Replace.Adaptive
variable {s : Script} {x y : Grid F}

section
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Strip} {u : Mem ℕ} {δ : ℝ}
variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}
variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {l₀ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns
variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}
variable {g₁ g₂ : V} {h₁ : ℕ}
open Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}
variable {u₀ u₁ : Assay F} {Λ : Set (Fin m)} {Z₁ : List (Fin n)}
  {A₁ : Form F (Fin n → F)} {f₁ : Module.Dual F (Fin n → F)}
variable {v₀ v₁ : Extension F}
variable {c₀ c₁ : Call F} {ε : Fin m ↪ Fin t}
open Circuit
variable {l₀ l₁ : List V} {Z₀ : List (Fin m)}
  {H H₀ : Form F (Fin m → F)} {G : Form F (Fin (Ledger.span n) → F)}
  {U₁ : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f₀ : Module.Dual F (Fin m → F)}

def indexOf (n i : ℕ) := if i < n then i else if i < n+n then i-n else i-(n+n)
def recoverIndex (n : ℕ) (u : Mem ℕ) :=
  tab 0 (Ledger.span n) (fun i => u (indexOf n i))

theorem recover_original (u : Mem ℕ) (i : Fin n) :
    recoverIndex n u (original n i).val = u i.val := by
  rw [recoverIndex,tab_in _ _ (original n i).isLt]
  change u (indexOf n i.val) = _
  rw [indexOf,ite_eq_left i.isLt]

theorem recover_socket (u : Mem ℕ) (g : V) (o : Bool) :
    recoverIndex n u (B.fresh o g).val = u (B.axis g).val := by
  rw [recoverIndex,tab_in _ _ (B.fresh o g).isLt]
  congr 1
  change indexOf n (offset o n + (B.axis g).val) = _
  unfold indexOf offset
  split_ifs <;> omega

theorem closed_port (c : ClosedCuts e B Λ l₀.toFinset) (a : ∀ g, B.axis g = e (j₁ g)) (g : V) :
    g ∈ l₀ ↔ j₁ g ∈ Λ := by
  have p : e (j₁ g) ∈ B.area g := a g ▸ B.mem g
  rw [← List.mem_toFinset]
  exact ⟨fun t => c.inside _ t _ p,fun t => c.cover _ t _ p⟩

/-! The whole corrected support restricted by a local mask agrees with the local list including its reserved pairs. -/
theorem select_whole
    (c : ClosedCuts e B Λ l₀.toFinset) (a : ∀ g, B.axis g = e (j₁ g)) (t : CutList l₁)
    (reg : ∀ i, i ∈ Z₀ ↔ i ∈ Δ) (ok : Exactly Δ Λ Z)
    (u : ∀ i : Fin m, f (e i).val = i.val)
    (z : ∀ i : Fin m, h i.val = true ↔ i ∈ Λ) (i : Fin (Ledger.span n)) :
    i ∈ wholeList e B l₀ Z ↔ i ∈ wholeList e B l₁ Z₀ ∧
      recoverIndex n f i.val < m ∧ h (recoverIndex n f i.val) = true := by
  have atAux (g : V) (o : Bool) :
      recoverIndex n f (B.fresh o g).val = (j₁ g).val := by
    rw [recover_socket,a,u]
  have atReal (i : Fin m) : recoverIndex n f (e.trans (original n) i).val = i.val :=
    (recover_original f (e i)).trans (u i)
  simp only [wholeList,List.mem_append,List.mem_reverse,List.mem_map,B.sockets.contains]
  constructor
  · rintro (⟨j,b,rfl⟩|⟨g,b,rfl|rfl⟩)
    · rw [atReal]
      obtain ⟨l,r⟩ := (ok j).mp b
      exact ⟨.inl ⟨j,(reg j).mpr r,rfl⟩,j.isLt,(z j).mpr l⟩
    · exact ⟨.inr ⟨g,t.all g,.inl rfl⟩,by
        change recoverIndex n f (B.fresh true g).val < m ∧ h (recoverIndex n f (B.fresh true g).val) = true
        rw [atAux]
        exact ⟨(j₁ g).isLt,(z _).mpr ((closed_port c a _).mp b)⟩⟩
    exact ⟨.inr ⟨g,t.all g,.inr rfl⟩,by
      change recoverIndex n f (B.fresh false g).val < m ∧ h (recoverIndex n f (B.fresh false g).val) = true
      rw [atAux]
      exact ⟨(j₁ g).isLt,(z _).mpr ((closed_port c a _).mp b)⟩⟩
  rintro ⟨⟨j,b,rfl⟩|⟨g,_,rfl|rfl⟩,_,v⟩
  · rw [atReal] at v
    exact .inl ⟨j,(ok j).mpr ⟨(z j).mp v,(reg j).mp b⟩,rfl⟩
  · change h (recoverIndex n f (B.fresh true g).val) = true at v
    rw [atAux] at v
    exact .inr ⟨g,(closed_port c a g).mpr ((z _).mp v),.inl rfl⟩
  change h (recoverIndex n f (B.fresh false g).val) = true at v
  rw [atAux] at v
  exact .inr ⟨g,(closed_port c a g).mpr ((z _).mp v),.inr rfl⟩

/-! External correctness conditions on the two input matrices. The dense row guarantee is needed only on active coordinates. -/
structure Port (c : Call F) (e : Fin m ↪ Fin n) (B : Base V n)
    (l : List V) (Z : List (Fin m)) (G : Form F (Fin (Ledger.span n) → F)) : Prop where
  exactMap : c.Accurate (e.trans (original n))
  inverse : ∃ f, c.src = recoverIndex n f ∧ ∀ i : Fin m, f (e i).val = i.val
  mask : ∀ i : Fin (Ledger.span n), c.chosen i.val = true ↔ i ∈ wholeList e B l Z
  cell : ∀ i : Fin (Ledger.span n), c.chosen i.val = true → ∀ j : Fin (Ledger.span n),
    c.coeff i.val j.val = physical G i j

structure LocalPort (c : Call F) (Δ : Set (Fin m)) (H : Form F (Fin m → F)) : Prop where
  exactMap : c.Accurate (Function.Embedding.refl (Fin m))
  mask : ∀ i : Fin m, c.chosen i.val = true ↔ i ∈ Δ
  cell : ∀ i : Fin m, c.chosen i.val = true → ∀ j : Fin m, c.coeff i.val j.val = physical H i j

theorem Port.select (p : Port c₀ e B l₁ Z₀ G)
    (c : ClosedCuts e B Λ l₀.toFinset) (a : ∀ g, B.axis g = e (j₁ g)) (t : CutList l₁)
    (reg : ∀ i, i ∈ Z₀ ↔ i ∈ Δ) (ok : Exactly Δ Λ Z)
    (z : ∀ i : Fin m, h i.val = true ↔ i ∈ Λ) (i : Fin (Ledger.span n)) :
    i ∈ wholeList e B l₀ Z ↔ c₀.chosen i.val = true ∧ c₀.src i.val < m ∧ h (c₀.src i.val) = true := by
  obtain ⟨f,y,b⟩ := p.inverse
  rw [y,p.mask]
  exact select_whole c a t reg ok b z i

end

/-! Realization of one contact-form question with an embedded odd-kernel call. -/
section
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}
variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}
variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {l₀ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns
variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}
variable {g₁ g₂ : V} {h₁ : ℕ}
open Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}
variable {u₀ u₁ : Assay F} {Λ : Set (Fin m)} {Z₁ : List (Fin n)}
  {A₁ : Form F (Fin n → F)} {f₁ : Module.Dual F (Fin n → F)}
variable {v₀ v₁ : Extension F}
variable {c₀ c₁ : Call F} {ε : Fin m ↪ Fin t}
open Circuit
variable {l₀ l₁ : List V} {Z₀ : List (Fin m)}
  {H H₀ : Form F (Fin m → F)} {G : Form F (Fin (Ledger.span n) → F)}
  {U₁ : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f₀ : Module.Dual F (Fin m → F)}
variable {w₁ d₁ t₁ : ℤ}

set_option maxHeartbeats 900000 in
theorem Port.ask (p : Port c₀ e B l₁ Z₀ (contactForm B.sockets B U₁ D l₁ (Pad e H)))
    (b : (c₀.extend s.1 x).Ready (e.trans (original n)))
    (a : ∀ g, B.axis g = e (j₁ g)) (t : CutList l₁)
    (reg : ∀ i, i ∈ Z₀ ↔ i ∈ Δ)
    (o₀ : o < s.count) (on : g o = true)
    (z : ∀ i : Fin m, masks s.1 o i.val = true ↔ i ∈ Λ)
    (d : (c₀.extend s.1 x).Knows o (f₀.comp (rollBack e B.sockets B U₁ D l₁)))
    (w : s.target o = w₁) (j : g₀ o = d₁) (q : s.duration o = t₁) :
    Question e B.sockets B U₁ D l₁ H (s.session m (simulate s.1 g c₀ c₁ x y))
      g₀ Δ o Λ w₁ d₁ t₁ f₀ := by
  refine ⟨o₀,z,q,w,j,?_⟩
  intro l Z _ c _ ok
  have a₁ := p.select c a t reg ok z
  have a₂ : ∀ i ∈ wholeList e B l Z, ∀ j : Fin (Ledger.span n),
      c₀.coeff i.val j.val = physical (contactForm B.sockets B U₁ D l₁ (Pad e H)) i j :=
    fun i f => p.cell i ((a₁ i).mp f).1
  have k := b.response o₀ z a₁ a₂ d
  intro q₀
  obtain ⟨u,v,r,h⟩ := k _ q₀
  refine ⟨u,v,r,fun i => ?_⟩
  rw [s.read o₀,simulate,mixed,ite_eq_left on]
  exact h i

/-! Realization of one strict lower request with the initial odd-kernel call. -/
set_option maxHeartbeats 850000 in
theorem LocalPort.ask (p : LocalPort c₁ Δ H₀)
    (b : (c₁.extend s.1 y).Ready (Function.Embedding.refl (Fin m)))
    (o₀ : o < s.count) (off : g o = false)
    (z : ∀ i : Fin m, masks s.1 o i.val = true ↔ κ₀.zone k (e i))
    (q : s.duration o = (κ₀.flags k).2.2.2.1)
    (d : ∀ f : Module.Dual F (Fin m → F), (∀ i, κ₀.past k (e i) = f (axis F i)) →
      (c₁.extend s.1 y).Knows o f)
    (w : ∀ Z : List (Fin m), Z.Nodup → Exactly Δ {i | κ₀.zone k (e i)} Z →
      s.target o = (κ₀.flags k).2.2.1 - weight (ξ ∘ e) Z ∧
      ∀ j, (κ₀.flags k).1 = (κ₀.axes j).val → g₀ o = B.side j - weight (B.side ∘ e) Z) :
    LowerRequest e κ₀ ξ B.side H₀ (s.session m (simulate s.1 g c₀ c₁ x y)) g₀ Δ k o := by
  refine ⟨o₀,z,q,?_⟩
  intro Z l ok
  obtain ⟨a,j⟩ := w Z l ok
  refine ⟨a,j,?_⟩
  intro f h
  have a₁ (i : Fin m) : i ∈ Z ↔ c₁.chosen i.val = true ∧
      c₁.src i.val < m ∧ masks s.1 o (c₁.src i.val) = true := by
    have e : c₁.src i.val = i.val := p.exactMap.backwards i
    rw [e,p.mask,z,ok]
    exact ⟨fun v => ⟨v.2,i.isLt,v.1⟩,fun v => ⟨v.2.2,v.1⟩⟩
  have a₂ : ∀ i ∈ Z, ∀ j : Fin m, c₁.coeff i.val j.val = physical H₀ i j :=
    fun i u => p.cell i ((a₁ i).mp u).1
  have k₁ := b.response (Λ:={i | κ₀.zone k (e i)}) o₀ z a₁ a₂ (d f h)
  intro r u
  obtain ⟨v,h₁,h₂,h₃⟩ := k₁ r u
  refine ⟨v,h₁,h₂,fun i => ?_⟩
  rw [s.read o₀,simulate,mixed,ite_eq_right (Bool.eq_false_iff.mp off)]
  refine (h₃ i).trans ?_
  by_cases a : κ₀.zone k (e i) <;> simp [a]

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks
