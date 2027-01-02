import NR15.Tier.OAArmCost
/-! Realization of the second-kind update from the highest eligible pin. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run RangeCheck
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

open NR15.Flag.Ordered.TF (emitted)
variable {r : Local F} {P R : Routes I} {w : Sequence S F}

variable {Z₀ t : ℝ} {a : Input F} {z : State} {u : Label F} {γ : Service F}

theorem serve_arm (p : Valid K h e χ f ρ a) (d : Covers χ S Z₀ t)
    (c₀ : UnitStar h i S)
    (m : {axis F i} ⊆ Space K h Q f)
    (l : Later K {axis F i} (Q \ S))
    (g : S ⊆ Q) (q : AllOrNone h (Q \ S))
    (v : Spells e (.second S i) u) (s : Sealed K h e f ρ (Q \ S) z) :
    ∃ y, Second ((env a,u),z) y t ∧ Sealed K h e f ρ Q y := by
  obtain ⟨B,P,g₀,a₀,l₀⟩ := s.built
  have e₀ : (u.1.1:ℝ) ≤ t := by
    rw [v.1.2,card_image_of_injective _ p.actual.inj]
    exact d.size
  have k₀ {R w} (k : Pick S ρ i P w) (b : Update K (secondRow F i w) P R) :
      Ready K h Q f ρ (secondRow F i w ++ B) R := by
    have t := prepend_second p.stars q disjoint_sdiff g₀ c₀ l m p.ranked k b
    rwa [union_sdiff_of_subset g] at t
  rcases pick_ok p v l₀ with ⟨b,k⟩|⟨b,j,Y,e₁,k⟩
  · refine ⟨z,⟨d.one,e₀,?_⟩,⟨B,P,k₀ k (trivial_update K P),a₀,l₀⟩⟩
    rw [b,ite_eq_right (by decide : false ≠ true)]
  have w := k
  rw [Pick] at w
  have h₀ := l₀ j
  rw [w.2.2.1,Points] at h₀
  obtain ⟨y,R,u₀,z₀,t₀,f₀⟩ :=
    deliver p d (unit_bound (zero_le_one.trans d.pos) e c₀ w.1 w.2.1 χ)
      (unit_sent c₀ w.1 w.2.1) a₀ l₀ h₀.2
      (disjoint_sdiff.mono_right (routed g₀ w.2.2.1))
  refine ⟨y,⟨d.one,e₀,?_⟩,⟨_,R,k₀ k z₀,t₀,f₀⟩⟩
  rw [ite_eq_left b]
  simp only [byArm,← e₁,v.2.2]
  simp only [env,p.actual.color]
  exact u₀

def Serve (γ : Service F) : Row (Step F) State :=
  fun x y t => if x.1.2.2.1 then First γ x y t else Second x y t

theorem pay_serve (g : Bill F γ) : Bill F (Serve γ) := by
  apply Bill.by_flag (fun x => x.1.2.2.1) (by circuit) (pay_first g) pay_second
  intro x y t h
  unfold Serve at h
  split at h
  · exact ⟨h.1,fun _ => h,fun k => (k (by assumption)).elim⟩
  exact ⟨h.1,fun k => False.elim (by contradiction),fun _ => h⟩

theorem serve_ok {b : Section I F}
    (r : Engine γ n Z₀) (p : Valid K h e χ f ρ a) (h₀ : Fintype.card I ≤ n)
    (d : Covers χ b.axes Z₀ t) (c₀ : Section.Cert K h b)
    (m : b.W ⊆ Space K h Q f) (l : Later K b.W (Q \ b.axes))
    (g : b.axes ⊆ Q) (q : AllOrNone h (Q \ b.axes))
    (v : Spells e b u) (s : Sealed K h e f ρ (Q \ b.axes) z) :
    ∃ y, Serve γ ((env a,u),z) y t ∧ Sealed K h e f ρ Q y := by
  cases b with
  | first =>
    obtain ⟨y,w,k⟩ := serve r p h₀ d c₀ m l g q v s
    exact ⟨y,by simpa [Serve,v.2.1] using w,k⟩
  | second =>
    obtain ⟨y,w,k⟩ := serve_arm p d c₀ m l g q v s
    exact ⟨y,by simpa [Serve,v.2.1] using w,k⟩

end NR15.Tier.OA
