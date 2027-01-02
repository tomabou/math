import NR15.Root.BayRooms

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Bay
open NR53 NR15.Run NR15.Root.Hollow Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {p : ℕ → I} {f v : ℕ → I → F} {D Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q : Finset I} {i j k : ℕ} {l m : I} {α β : Bool}
    {x y z g : I → F}

variable (w : Plan K P V D p f t) (q : Chosen K P V D Y)


include w q

theorem Plan.contacts (d : ∀ α, (K *ᵥ x) (t α) = 0)
    (b : ∀ i ∈ P, ∀ l ∈ Y i, (K *ᵥ x) l = c i * f i l) :
    Contacts K (whole P Y t) (stamp P Y f) x (fun i => c i.val) := by
  classical
  intro l m
  change _ = ∑ i : ↥P, c i.val * trim (Y i.val) (f i.val) l
  rcases mem_whole.mp m with ⟨i,h,g⟩|⟨α,rfl⟩
  · rw [sum_eq_single_of_mem ⟨i,h⟩ (mem_univ _),trim_in g,b _ h l g]
    intro j _ z
    rw [trim_on _ _ _ (fun y => disjoint_left.mp
      (w.away q j.property h (fun r => z (Subtype.ext r))) y g),mul_zero]
  rw [d]
  exact (sum_eq_zero fun j _ => by rw [trim_on _ _ _ (w.leave q j.property _),mul_zero]).symm

omit q in
theorem Plan.eval (h : i ∈ P) (l₀ : l ∈ D i)
    (z : ∀ y, Unseen (D i) (f i) y → Hollow.link K y x = 0) :
    (K *ᵥ x) l = (K *ᵥ x) (p i) * f i l := by
  have t := z _ ((w.endAt _ h).correction (on_axis l₀))
  rw [Hollow.link,sub_dotProduct,smul_dotProduct,axis_dot,axis_dot,dot_axis,
    smul_eq_mul,mul_comm,sub_eq_zero] at t
  exact t

/-- Transit contacts skip the entire internal block. -/
theorem Plan.transit (s : j ∈ P ∩ V) (r : Rad K (Y j) x) (o : f j ⬝ᵥ x = 0)
    (z : c j = 0) (b : ∀ i ∈ P, i ≠ j → (K *ᵥ x) (p i) = c i) :
    Contacts K (whole P Y t) (stamp P Y f) x (fun i => c i.val) := by
  have y := (mem_inter.mp s).1
  have a : Unseen (D j) (f j) x := ⟨r.1.mono (q.sub j y),o⟩
  refine w.contacts q (fun α => w.bound j y α _ a) (fun i m l h => ?_)
  by_cases e : i = j
  · subst i; rw [r.2 _ h,z,zero_mul]
  rw [w.eval m (q.sub i m h) (fun t g => w.wall _ m _ y e _ _ g a),b _ m e]

theorem Plan.tip (α : Bool) (b : ∀ i ∈ P, K (p i) (t α) = c i) :
    Contacts K (whole P Y t) (stamp P Y f) (axis F (t α)) (fun i => c i.val) := by
  have t₀ (l : I) : (K *ᵥ axis F (t α)) l = K l (t α) := dot_axis ..
  refine w.contacts q (fun β => (t₀ _).trans (w.pair _ _)) ?_
  intro i m l h
  rw [w.eval m (q.sub i m h) ?_,t₀,b _ m]
  intro x r
  rw [Hollow.link,w.alt.skew,axis_dot,w.bound _ m _ _ r,neg_zero]

end NR15.Root.Bay
