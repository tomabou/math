import WLMI.Distances.ThreeSearch

/-! # Inverting an array of optional indices in near-linear time -/
noncomputable section
namespace WLMI.Scatter
open Function
variable {K : Type} [Field K] [DecidableEq K] {m n h : ℕ}

def post (a : Lab m n) (i : Fin m) (p : Lab n m) :=
  match a i with
  | none => p
  | some e => update p e (some i)

def array (a : Lab m n) (l : List (Fin m)) : Lab n m :=
  l.foldr (post a) (fun _ => none)

theorem eq_fold (a : Lab m n) (e : Fin n) (l : List (Fin m)) :
    l.foldr (fun i z => better (if a i = some e then some (0,i) else none) z) none =
      (array a l e).map (fun i => (0,i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons,ih]
    change _ = (post a i (array a l) e).map _
    cases hi : a i with
    | none => simp [post,hi,better]
    | some f =>
      by_cases he : e = f
      · subst f
        cases hx : array a l e <;> simp [post,hi,better]
      · simp [post,hi,he,Ne.symm he,better]

theorem eq_locate (a : Lab m n) : array a (List.finRange m) = locate a := by
  funext e
  unfold locate scan
  rw [eq_fold]
  cases array a (List.finRange m) e <;> rfl

open Model Model.Build

variable (A : Buffer.Store K (Option (Fin m)) n (100*(h+1)*n) (100*(h+1)))

def step (a : Lab m n) (i : Fin m) (p : A.Data) : A.Data :=
  match a i with
  | none => p
  | Option.some e => A.set p e (Option.some i)

theorem array_ok (a : Lab m n) (l : List (Fin m)) :
    l.foldr (step A a) (A.load (fun _ => none)) = A.load (array a l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons,ih]
    change _ = A.load (post a i (array a l))
    cases he : a i <;> simp [step,post,A.write,he]

def stepCode : Build K (fun z : Lab m n × Fin m × A.Data => step A z.1 z.2.1 z.2.2)
    (100+100*(h+1)) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Lab m n × Fin m × A.Data => z.1 z.2.1)
      (f := fun z => z.2.2) (g := fun z e => A.set z.2.2 e (Option.some z.2.1)) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · exact (pair (atom .fst).proj₂.proj₂
        (pair (atom .snd) (Build.some (atom .fst).proj₂.proj₁))).seq A.change
    · intro z; unfold step; cases z.1 z.2.1 <;> rfl
  · omega

def cost (m n h : ℕ) := 400*(m+n+1)*(h+1)

def code (A : Buffer.Store K (Option (Fin m)) n (100*(h+1)*n) (100*(h+1))) :
    Build K (@locate m n) (cost m n h) := by
  apply Build.limit
  · exact ((Build.fold (g := step A) ((table (atom .nil)).seq A.make) (stepCode A)).seq
      A.unload).equal (by intro a; rw [array_ok,A.read_all,eq_locate])
  · unfold cost; ring_nf; omega

end WLMI.Scatter
