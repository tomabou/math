import NR15.Tier.DecodeEnum
/-! The running answer set after visiting a prefix of labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Decode
open NR53 Finset NR15.Root.DNS NR15.Root.DNS.RangeCheck NR15.Run
open NR15.Root.Flag (Sequence)
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {p h n m k : ℕ} {J : Selection p} {K : Selection (p+h)}
  {M : Mem Stack} {a : Stack} {e : I → ℕ} {o : I → I}
  {d : I → Selection m} {X : Finset I} {w : Sequence I F} {y : OA.Output}
  {t : ℝ}

open SignedTerminal (Output)
variable {o₀ : Output} {T : Set (Selection p)} {V : Set (Selection (p+h))}

def project (p h : ℕ) (V : Set (Selection (p+h))) : Set (Selection p) :=
  insert ∅ (unextended h ⁻¹' V)
def keep (p : ℕ) (o : Output) (a : Stack) :=
  if eligible p a then push o a else o

theorem keep_ok (y₀ : Lists p (project p h V) o₀) (b : K ∉ V)
    (w : Stack.Lists a (K.image Fin.val)) :
    Lists p (project p h (insert K V)) (keep p o₀ a) := by
  unfold keep
  split
  next g =>
    obtain ⟨q,n,t⟩ := admit_to w g
    have y : Sparse.touched p a ∉ project p h V := by
      rintro (z|v)
      · exact n z
      exact b (q ▸ (show unextended h (Sparse.touched p a) ∈ V from v))
    suffices v : project p h (insert K V) = insert (Sparse.touched p a) (project p h V) from
      v.symm ▸ y₀.push t y
    ext J
    simp only [project,Set.mem_insert_iff,Set.mem_preimage,← q,
      (inject_label h p).eq_iff]
    tauto
  next g =>
    have v : project p h (insert K V) = project p h V := by
      ext J
      simp only [project,Set.mem_insert_iff,Set.mem_preimage]
      have q : unextended h J = K → J = ∅ :=
        fun u => by_contra fun m => g (admit_of w u m)
      tauto
    rwa [v]

def row (y : OA.Output) (j : ℕ) := y.2 (y.1-1-j)
def build (p : ℕ) (M : Mem Stack) (y : OA.Output) (n : ℕ) :=
  NR53.scan blank (fun j o => keep p o (flatten M (row y j))) n
def decodeAll (p : ℕ) (M : Mem Stack) (y : OA.Output) := build p M y y.1

variable {L : Fin n → Selection (p+h)}

def imageUp (L : Fin n → Selection (p+h)) (k : ℕ) :=
  L '' {i | i.val < k}

theorem build_ok (u : Function.Injective L)
    (l : ∀ j : Fin n, Stack.Lists (flatten M (row y j.val)) ((L j).image Fin.val))
    (g : k ≤ n) :
    Lists p (project p h (imageUp (p:=p) (h:=h) L k)) (build p M y k) := by
  induction k with
  | zero => simpa [project,imageUp,build,NR53.scan] using blank_ok p
  | succ k ih =>
    let j : Fin n := ⟨k,g⟩
    have b : L j ∉ imageUp (p:=p) (h:=h) L k := by
      rintro ⟨i,t,d⟩
      obtain rfl := u d
      exact lt_irrefl k t
    have q : imageUp (p:=p) (h:=h) L (k+1) =
        insert (L j) (imageUp (p:=p) (h:=h) L k) := by
      have v : {i : Fin n | i.val < k+1} = insert j {i | i.val < k} := by
        ext i
        simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Fin.ext_iff,j]
        omega
      rw [imageUp,v,Set.image_insert_eq]
      rfl
    rw [q]
    exact keep_ok (ih (by omega)) b (l j)

theorem decode_ok (u : Function.Injective L)
    (l : ∀ j : Fin n, Stack.Lists (flatten M (row y j.val)) ((L j).image Fin.val))
    (g : y.1 = n) :
    Lists p (project p h (Set.range L)) (decodeAll p M y) := by
  have e : imageUp (p:=p) (h:=h) L n = Set.range L := by
    simp [imageUp]
  rw [decodeAll,g,← e]
  exact build_ok u l le_rfl

end NR15.Tier.Study.Decode
