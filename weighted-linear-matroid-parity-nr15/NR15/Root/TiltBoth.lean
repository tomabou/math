import NR15.Root.TiltPromote

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tilt
open NR53 Finset
open NR15.Root.Index (Job)
open NR15.DP NR15.Root.Relay
variable {F : Type} [Field F] {P Q R V E S T : Finset ℕ} {A B C Y : Columns F}
    {a b c d x y z : Col F} {i j h k l : ℕ} {m : ℕ → ℕ}


theorem Owned.top (o : Owned R V A B a b E S) (w : Best R (Pair V A a b) P)
    (h : Q ⊆ R) (t : Pair V B a b Q) : Covers P Q := by
  obtain ⟨_,p,d,k,_⟩ := o.up h t
  exact chain (w.top _ p d) k

theorem Owned.strict (o : Owned R V A B a b E S) (w : Best R (Pair V A a b) P)
    (h : Q ⊆ R) (t : Pair V B a b Q) (n : Covers Q P) :
    Q = P ∧ ∀ j ∈ Q, j ∈ E → j ∉ S := by
  obtain ⟨_,p,d,k,m⟩ := o.up h t
  exact ⟨n.anti (o.top w h t),m (k.anti (chain n (w.top _ p d)))⟩

theorem Owned.exchange (o : Owned R V A B a b E S) (r : Owned R V B A a b E T)
    (w : Best R (Pair V A a b) P) : Best R (Pair V B a b) P := by
  obtain ⟨Q,q,d,k,_⟩ := r.up w.sub w.ok
  obtain rfl := k.anti (o.top w q d)
  exact ⟨q,d,fun _ => o.top w⟩

theorem read_act (n : i ∉ P) (x c : Col F) :
    read (insert i P) (Function.update (-x) i 1) c = act P i x c := by
  have z : read P (Function.update (-x) i 1) c = read P (-x) c :=
    read_congr (fun j p => Function.update_of_ne (fun e : j = i => n (e ▸ p)) _ _) (fun _ _ => rfl)
  rw [read_insert n,Function.update_self,one_mul,z]
  simp [act,DP.read,neg_mul,sub_eq_add_neg]

/-- CH9. No elimination on a dead output is needed for this identity. -/
theorem Owned.project (o : Owned R V A B a b E S) (w : Best R (Pair V A a b) P)
    (g : Open R V A) (r : Reach R V A a b P i) (v : Project V A a b P i x) :
    Project V B a b P i x := by
  refine ⟨fun j h => ?_,v.first,v.second⟩
  by_cases p : j ∈ E
  · by_contra n
    have h₀ := sub_ne_zero.mpr (Ne.symm n)
    obtain ⟨k,t,l,_,_,u,_,y⟩ := o.pick _ p _ (insert_subset r.row.1 w.sub)
      (Function.update (-x) i 1) ((read_act r.row.2 x _).trans_ne h₀)
    rw [read_act r.row.2] at y
    apply y
    rcases l.eq_or_lt with rfl|l
    · exact sub_eq_zero.mpr (v.transit _ h).symm
    exact u.killed w g (mem_inter.mp h).1 t l r v
  rw [o.same _ p,v.transit _ h]

end NR15.Root.Tilt
