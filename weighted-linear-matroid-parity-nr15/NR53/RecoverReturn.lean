import NR53.RecoverShot
import NR53.Assemble

/-! All selected children can be joined with one common nonzero multiplier. Their full coefficients and signed costs are still present in the family. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge.Recover
open Matrix Finset Module Skew
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {P : FamilyOut F I} {p s : I → ℤ} {j : I} {L : Set I}
  {d : F} {z v : I → F} {w b : ℤ} {x : Ext F (I → F)}

section
open Cofactor
variable {V : Type} {Q : H → FamilyOut F I} {S : Set H} {a : V → H}
  {g : V → F} {m : V × Bool → I → F} {l : List V}

def Resolved (Q : H → FamilyOut F I) (a : V → H) (g : V → F)
    (m : V × Bool → I → F) :=
  ∀ i, ∃ w b x, ∃ c : F, c ≠ 0 ∧ Q (a i) w b x (c • pair g m i)

omit [Fintype I] in
theorem resolved (j : V → I) (r : ∀ i, m (i,false) = axis F (j i))
    (u : ∀ i, Has (Q (a i)) (j i) (g i) (m (i,true))) :
    Resolved Q a g m := by
  intro i
  unfold pair
  rw [r]
  exact u i

omit [Fintype I] [DecidableEq I] in
theorem Resolved.join (r : Resolved Q a g m) (v : Function.Injective a)
    (u : l.Nodup) (h : ∀ i ∈ l, a i ∈ S) :
    ∃ w b x, ∃ c : F, c ≠ 0 ∧ Join Q S w b x (c • product g m l) := by
  induction l generalizing S with
  | nil =>
    exact ⟨0,0,1,1,one_ne_zero,by rw [one_smul]; exact .empty _⟩
  | cons i l ih =>
    obtain ⟨z,n⟩ := List.nodup_cons.mp u
    obtain ⟨w,b,x,c,ne,q⟩ := r i
    have t : ∀ j ∈ l, a j ∈ S \ {a i} := by
      intro j p
      exact ⟨h _ (List.mem_cons_of_mem _ p),fun e => z (v e ▸ p)⟩
    obtain ⟨k,d,y,e,j,p⟩ := ih n t
    refine ⟨w+k,b+d,x*y,c*e,mul_ne_zero ne j,?_⟩
    have w := Join.take (h i List.mem_cons_self) q p
    rw [smul_mul_assoc,mul_smul_comm,smul_smul] at w
    exact w

variable [Fintype V] [DecidableEq V]

end

/-! The cofactor answer in the source coordinates is already correct off the pin. Clearing just the pin gives the actual returned vector. -/
section

def clear (j : I) : (I → F) →ₗ[F] (I → F) := rebase j 0

@[simp] theorem clear_self (v : I → F) : clear j v j = 0 := by
  rw [clear,rebase_same,zero_dotProduct]

theorem clear_other (v : I → F) {i : I} (n : i ≠ j) : clear j v i = v i :=
  rebase_other n _ _

theorem clear_dot (h : z j = 0) (v : I → F) : z ⬝ᵥ clear j v = z ⬝ᵥ v := by
  simp [clear,rebase,dotProduct_add,dotProduct_smul,dot_axis,h]

theorem same (j : I) (d : F) (f v : I → F) :
    blade j d (rebase j f v) = blade j d (clear j v) := by
  simp only [blade,clear,basisElt,rebase,LinearMap.coe_mk,AddHom.coe_mk,
    map_add,map_smul,mul_add,mul_smul_comm,gen_self,smul_zero]

def out (j : I) (y : Option I → F) := blade j (y none) (clear j (y ∘ some))

theorem scaled (j : I) (y : Option I → F) (c : F) : out j (c • y) = c • out j y := by
  have u : (c • y) ∘ some = c • (y ∘ some) := rfl
  rw [out,out,u,map_smul,blade,blade,Pi.smul_apply,smul_add,map_smul,
    mul_smul_comm,smul_smul,smul_eq_mul]

variable {D : Family F I U} {R : Hubs D H}

theorem read (R : Hubs D H) (j : I) (f : I → F) (x : Ext F (I → F)) :
    branch R j f x = out j (Cofactor.read f ((matrixForm D.form).C x)) := by
  rw [branch_apply,out]
  exact same j _ f _

end

/-! Normalized branch response from the regular two-terminal matrix. Only the physical value is returned, so no evaluation of an exterior element or a scaling factor is required. -/
section
open Cofactor

section
variable {V : Type} {Q : H → FamilyOut F I} {S : Set H} {a : V → H}
  {g : V → F} {m : V × Bool → I → F} {l : List V}
variable [Fintype V] [DecidableEq V]
  {D : Family F I U} {R : Hubs D H} [Fintype U]
  {E : R.Resolution} {k : H} {f : I → F} {A : Form F (I → F)}

theorem Resolved.report (r : Resolved Q a g m) (u : Function.Injective a)
    (h : ∀ i, E.together k (a i)) (e : z j = 0)
    (t : Test (merged (matrixForm D.form) g m) (project m (E.row k)) (project m z) 0) :
    let y := up (matrixForm D.form) g m (E.row k) z
    Shot (parent E k j f A Q) j z (y none) (clear j (y ∘ some)) := by
  let l := (univ (α:=V)).toList
  obtain ⟨w,b,x,c,n,p⟩ := r.join (S:={b | E.together k b}) u univ.nodup_toList
    (fun i _ => h i)
  obtain ⟨v,y,q⟩ := physical (matrixForm D.form) g m (l:=l) univ.nodup_toList
    (by simp [l]) (E.row k) z t
  dsimp only
  refine ⟨?_,clear_self _,?_⟩
  · refine ⟨w,b,_,_,mul_ne_zero n v,_,_,p,rfl,?_⟩
    conv_lhs => rw [map_smul,Recover.read,y,scaled,smul_smul]
    rfl
  · rw [clear_dot e]
    rw [dotProduct,Fintype.sum_option] at q
    simpa [Skew.cons,dotProduct,Function.comp_def] using q

variable {u : I → F}

end

/-! Separate the private d-channel by two formal slots per child. No assumption about independent real responses is used in the bilinear identity. -/
section
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Body (F I V : Type) := (I → F) × (V × Bool → F)

def cross (A : Form F (I → F)) : Form F (Body F I V) :=
  ((matrixForm (slots_alt (fun _ : V => (1:F)))).pull
    (LinearMap.snd F (I → F) (V × Bool → F))).plus
    (A.pull (LinearMap.fst F _ _))

def seat (g : V → F) (m : V × Bool → I → F) (i : V × Bool) : Body F I V :=
  (m i,(if i.2 then g i.1 else 1) • axis F i)

def inject : (I → F) →ₗ[F] Body F I V :=
  LinearMap.inl F _ _

def token (F I : Type) [Field F] (i : V) : Body F I V := (0,axis F (i,true))

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem flexible (g : V → F) (m : V × Bool → I → F) (i : V) :
    seat g m (i,true) = g i • token F I i + inject (m (i,true)) := by
  simp [seat,token,inject,Prod.smul_mk,Prod.mk_add_mk]

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem fixed (g : V → F) (m : V × Bool → I → F) (i : V) :
    seat g m (i,false) = (m (i,false),axis F (i,false)) := by simp [seat]

omit [Fintype I] [DecidableEq I] in
theorem matrix (A : Form F (I → F)) (g : V → F) (m : V × Bool → I → F) :
    (cross A).table (seat g m) = merged A g m := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change (matrixForm (slots_alt (fun _ : V => (1:F)))).val
    ((if a then g i else 1) • axis F (i,a))
    ((if b then g j else 1) • axis F (j,b)) + _ = _
  rw [map_smul,map_smul,LinearMap.smul_apply,matrix_at,smul_eq_mul,smul_eq_mul]
  simp only [merged,Matrix.add_apply]
  congr 1
  by_cases h : i=j
  · subst j;cases a <;> cases b <;> simp [slots]
  · simp [slots,h]

end

end

end NR53.Wedge.Recover
