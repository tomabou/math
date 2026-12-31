import Rank2.Internal.AuditBasin

/-! Simultaneous descents with paths supplied by charged parent lookups.
A single rerooted outer tree serves all stages of the second phase. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Play
open Internal Internal.Cut Expose Expose.Play Expose.Device
open Internal.Bridge (frames)
open scoped Classical

variable {m d n b i : ℕ} {x y r t u w l : Fin m} {G : Roads m}
    {f : Gear d m (frames m)} {P : Claim m} {B : Basin x y r} {p : Grow.Parent m}

theorem race {o : Fin m} (s₀ : Recorded G o) {F : Grow.Relation m} (a : BasinInfo B)
    (hu : u ∈ B.X) (hbit : (u,t) ∈ B.net.arcs)
    (pt : Expose.Play.Trail F B.Xᶜ t r n) (hf : n ≤ m+2)
    (hb : LeadsTo P B.top)
    (he : ∀ {a b}, F a b → LeadsTo P (edge a b))
    (hi : i < 2*m) (hk : After B f G (i+1) b) :
    game f G i (9*m+10+b) P := by
  have h := rules f G
  rw [show 9*m+10+b = m+(3*(2*m+2)+1+(m+(1+(1+(1+(m+b)))))) by omega]
  apply inner a.tree hu
  intro j hj pu
  refine h.infer (Q := add P (bad x r u t)) (fun e => ⟨e,((hb e).reached hbit).2⟩) ?_
  refine h.descent (fun e => (hb e).pivot.left)
    (fun ha => fun e => (hb e).live (B.tree.symm ha)) he ?_ pu pt (2*m+2) (by omega)
  exact fun _ hu _ ht k l => h.infer (hb.both _) (touch s₀ a hu ht k l hi hk)

theorem splice {o : Fin m} (s₀ : Recorded G o) (a : BasinInfo B) (hu : u ∈ B.X) (hbit : (u,t) ∈ B.net.arcs)
    (pt : Expose.Play.Trail (Graph G.arcs) B.Xᶜ t w n) (hf : n ≤ m)
    (hw : w ∉ B.X) (hl : l ∈ B.X) (he : Graph G.arcs w l)
    (hi : i < 2*m) (hk : After B f G (i+1) b) (hk' : After B f G i b) :
    game f G i (1+(1+(9*m+10+b))) (add B.top (known G)) := by
  have h := rules f G
  apply h.testEdge y w
  · apply h.check (Trio w y r)
    let F := fun a b => Graph G.arcs a b ∨ a = w ∧ b = y ∨ a = y ∧ b = r
    have pw : Expose.Play.Trail F B.Xᶜ w r 2 :=
      .step hw (.inr (.inl ⟨rfl,rfl⟩)) (.step B.avoids (.inr (.inr ⟨rfl,rfl⟩))
        (.here r B.outside))
    apply race s₀ a hu hbit ((pt.mono (fun _ _ e => Or.inl e)).append pw)
      (by omega) (fun e => e.1.1.1) _ hi hk
    rintro a b (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact fun d => d.1.1.2 e
    · exact fun d => Good.reverse d.2 (i := 1) (j := 0) d.1.2
    exact fun d => d.1.1.1.pivot.right
  exact h.pay (by omega) (expand a hl hw (fun e => e.1.1)
    (fun e => e.1.2 (G.symm he)) (fun e => e.2) hk')

theorem basinStep {o : Fin m} (s₀ : Recorded G o) (a : BasinInfo B) (outerTree : Grow.Forest (Graph G.arcs) {r} Set.univ p)
    (hi : i < 2*m) (hk : After B f G (i+1) b) (hk' : After B f G i b) :
    game f G i (11*m+12+b) B.top := by
  have h := rules f G
  rw [show 11*m+12+b = m+(m+(1+(1+(9*m+10+b)))) by omega]
  have hne : B.X ≠ {r}ᶜ := fun e =>
    B.avoids (e.symm ▸ (show y ∈ ({r}ᶜ : Set (Fin m)) from B.yr))
  apply cross a.net B.first B.second B.outside hne
  intro u hu t ht _ hbit
  apply outer outerTree ht
  intro s n hn pt hend
  apply h.known
  rcases hend with e|⟨hl,he⟩
  · subst s
    exact h.pay (by omega) (race s₀ a hu hbit pt (by omega)
      (fun e => e.1) (fun hg => fun e => e.2 hg) hi hk)
  exact splice s₀ a hu hbit pt hn pt.last hl he hi hk hk'

theorem basin {o : Fin m} (s₀ : Recorded G o) (a : BasinInfo B) (outerTree : Grow.Forest (Graph G.arcs) {r} Set.univ p)
    (n : ℕ) (hn : m ≤ B.X.ncard+n) (hi : i+n ≤ 2*m) :
    game f G i ((11*m+12)*n) B.top := by
  induction n generalizing i B with
  | zero => have := proper B.X B.outside; omega
  | succ n ih =>
    rw [Nat.mul_succ,add_comm]
    apply basinStep s₀ a outerTree (by omega)
    · exact fun _ d hd => ih d (by omega) (by omega)
    · exact fun _ d hd => ih d (by omega) (by omega)

end Rank2.Audit.Play
