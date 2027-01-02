import NR15.Root.VaultJobs

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Vault
open NR53 NR15.Run Finset NR15.Root.Port
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.RangeCheck NR53.Skew Matrix Schur

variable {X Y F : Type} [Field F] [DecidableEq F] {s t : Stack}
    {n m k a b : ℕ} {A : Finset ℕ} {l : Mem Y} {f : ℕ → Y}

def sprinkle (s : Stack) (l : Mem Y) (f : ℕ → Y) :=
  NR53.scan l (fun i d => store d (s.2 i) (f i))

def scatter (s : Stack) (l : Mem Y) (f : ℕ → Y) := sprinkle s l f s.1

theorem sprinkle_on (u : Stack.Lists s A) (h : a < n) (v : n ≤ s.1) :
    sprinkle s l f n (s.2 a) = f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    change store (sprinkle s l f n) (s.2 n) (f n) (s.2 a) = _
    by_cases r : n = a
    · subst n; rw [store_same]
    have x : s.2 a ≠ s.2 n := fun y => r (u.inj (mem_range.mpr (by omega))
      (mem_range.mpr (by omega)) y.symm)
    rw [store_other _ _ x,ih (by omega) (by omega)]

theorem sprinkle_off (u : Stack.Lists s A) (h : a ∉ A) (v : n ≤ s.1) :
    sprinkle s l f n a = l a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change store (sprinkle s l f n) (s.2 n) (f n) a = _
    rw [store_other _ _ (fun m : a = s.2 n => h (m.symm ▸ u.get v)),ih (by omega)]

theorem scatter_on (u : Stack.Lists s A) (h : a < s.1) :
    scatter s l f (s.2 a) = f a := sprinkle_on u h le_rfl

theorem scatter_off (u : Stack.Lists s A) (h : a ∉ A) :
    scatter s l f a = l a := sprinkle_off u h le_rfl

theorem quick_scatter {b d : X → ℕ} {g : X → Stack} {p : X → Mem Y} {f : X → ℕ → Y}
    (u : Fixed F g) (a : Quick F b p)
    (z : Quick F (fun x : X × ℕ => d x.1) (fun x => f x.1 x.2))
    (h : ∀ x, (g x).1 * (d x+1) ≤ b x) :
    Quick F b (fun x => scatter (g x) (p x) (f x)) := by
  let V := (X × ℕ) × Mem Y
  let r (v : V) := store v.2 ((g v.1.1).2 v.1.2) (f v.1.1 v.1.2)
  apply Quick.loop (s:=fun x => sprinkle (g x) (p x) (f x)) (r:=r)
    u.fst a (d:=d) _ (fun _ _ _ => rfl) h
  have w : Quick F (fun v : V => d v.1.1) (fun v => f v.1.1 v.1.2) :=
    z.compose (show Fixed F (fun v : V => v.1) by circuit)
  have k : Fixed F (fun v : V => (g v.1.1).2 v.1.2) :=
    ((Fixed.left.fst.seq u).snd.get Fixed.left.snd)
  exact ((Quick.fixed _ (Fixed.right.pair k)).pair w).thenFixed
    (show Fixed F (fun v : (Mem Y × ℕ) × Y => store v.1.1 v.1.2 v.2) by circuit)

end NR15.Root.Vault
