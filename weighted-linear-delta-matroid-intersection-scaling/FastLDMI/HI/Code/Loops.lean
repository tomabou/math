import FastLDMI.HI.Code.Plan

/-!
# Combinators for list, vector and mask instructions
-/
namespace FastLDMI.HI.Code.Plan
open LDMI Finset Sum
variable {T I R K A B C U : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq R] [Field K] [DecidableEq K]
    {z : Schedule T I R} {n m j : ℕ}
    {f : A × U → B} {p : A × U → Prop} {l : A → List U} {s t u : A → ℕ}

def axis (z : Schedule T I R) (K A : Type) [Field K] [DecidableEq K] (r : Lane T I R U) :
    Plan z K (fun _ : A => (r.axis z).indices) (fun _ => 1) :=
  ⟨_,.indices r,fun _ => le_rfl⟩

def ordinal [DecidableEq U] (z : Schedule T I R) (K A : Type) [Field K] [DecidableEq K]
    (r : Lane T I R U) :
    Plan z K (fun _ : A => orderOf (r.axis z)) (fun _ => 4 + (r.axis z).len * 5) :=
  ⟨_,.ordinal r (fun n h => (r.axis z).nodup.idxOf_getElem n h),
    fun _ => (visit_const _ _).le⟩

def interval {lo hi : A → ℕ} (a : Plan z K lo s) (b : Plan z K hi t) :
    Plan z K (fun x => HI.interval (lo x) (hi x)) (fun x => s x + t x + 4 + (hi x-lo x)*4) :=
  ⟨_,.interval a.run b.run,fun x =>
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (a.le x) (b.le x)) _) _⟩

def vector (r : Lane T I R U) {v : A × U → ℕ} (a : Plan z K f v) :
    Plan z K (fun x i => f (x,i))
      (fun x => visit (r.axis z).indices (fun i => v (x,i))) :=
  ⟨_,.vector r a.run,fun _ => visit_mono fun _ _ => a.le _⟩

def tab (r : Lane T I R U) (a : Cell z K f n) :
    Plan z K (fun x i => f (x,i)) (fun _ => 4 + (r.axis z).len * (n+4)) :=
  (vector r a.plan).cap (fun _ => (visit_const _ _).le)

def bits [Fintype U] (r : Lane T I R U) [DecidablePred p] {v : A × U → ℕ}
    (a : Plan z K p v) :
    Plan z K (fun x => univ.filter (fun i => p (x,i)))
      (fun x => 1 + visit (r.axis z).indices (fun i => v (x,i)+2)) :=
  ⟨_,.mask r a.run,fun _ => Nat.add_le_add_left (visit_mono
    (fun _ _ => Nat.add_le_add_right (a.le _) _)) _⟩

def mask [Fintype U] (r : Lane T I R U) [DecidablePred p] (a : Cell z K p n) :
    Plan z K (fun x => univ.filter (fun i => p (x,i)))
      (fun _ => 1 + (4 + (r.axis z).len * (n+6))) :=
  (bits r a.plan).cap (fun _ => Nat.add_le_add_left (visit_const _ _).le _)

def mark [DecidableEq U] (r : Lane T I R U) (a : Plan z K l t) :
    Plan z K (fun x => (l x).toFinset)
      (fun x => t x + (2 + (4 + (r.axis z).len*5) + (4 + (l x).length*8))) := by
  refine ⟨_,.mark r a.run,fun x => Nat.add_le_add (a.le x) ?_⟩
  simp [markTime,visit_const]

def listMap {v : A × U → ℕ} (a : Plan z K l t) (b : Plan z K f v) :
    Plan z K (fun x => (l x).map (fun i => f (x,i)))
      (fun x => t x + visit (l x) (fun i => v (x,i)+1)) :=
  ⟨_,.map a.run b.run,fun x => Nat.add_le_add (a.le x)
    (visit_mono (fun _ _ => Nat.add_le_add_right (b.le _) _))⟩

def map (a : Plan z K l t) (b : Cell z K f n) :
    Plan z K (fun x => (l x).map (fun i => f (x,i)))
      (fun x => t x + (4 + (l x).length*(n+5))) :=
  (a.listMap b.plan).cap fun _ => Nat.add_le_add_left (visit_const _ _).le _

def filter [DecidablePred p] (a : Plan z K l t) (b : Cell z K p n) :
    Plan z K (fun x => (l x).filter (fun i => p (x,i)))
      (fun x => t x + (4 + (l x).length*(n+7))) :=
  ⟨_,.filter a.run b.plan.run,fun x => Nat.add_le_add (a.le x)
    (visit_le (n := n+3) fun _ _ => Nat.add_le_add_right (b.le _) _)⟩

def collect {f : A × U → Option B} (a : Plan z K l t) (b : Plan z K f (fun _ => n)) :
    Plan z K (fun x => (l x).filterMap (fun i => f (x,i)))
      (fun x => t x + (4 + (l x).length*(n+7))) :=
  ⟨_,.collect a.run b.run,fun x => Nat.add_le_add (a.le x)
    (visit_le (n := n+3) fun _ _ => Nat.add_le_add_right (b.le _) _)⟩

def any [DecidablePred p] (a : Plan z K l t) (b : Cell z K p n) :
    Plan z K (fun x => (l x).any (fun i => p (x,i)) = true)
      (fun x => t x + (4 + (l x).length*(n+5))) :=
  ⟨_,.any a.run b.plan.run,fun x => Nat.add_le_add (a.le x)
    (visit_le (n := n+1) fun _ _ => Nat.add_le_add_right (b.le _) _)⟩

def all [DecidablePred p] (a : Plan z K l t) (b : Plan z K p (fun _ => n)) :
    Plan z K (fun x => (l x).all (fun i => p (x,i)) = true)
      (fun x => t x + (4 + (l x).length*(n+5))) :=
  ⟨_,.all a.run b.run,fun x => Nat.add_le_add (a.le x)
    (visit_le (n := n+1) fun _ _ => Nat.add_le_add_right (b.le _) _)⟩

def sum {l : A → List ℤ} (a : Plan z K l t) :
    Plan z K (fun x => (l x).sum) (fun x => t x + (4 + (l x).length*5)) :=
  ⟨_,.sum a.run,fun x => Nat.add_le_add (a.le x) (visit_const _ _).le⟩

def seek {f : A × U → Option B} (a : Plan z K l t) (b : Cell z K f n) :
    Plan z K (fun x => HI.seek (fun i => f (x,i)) (l x))
      (fun x => t x + 2 + (1 + (l x).length*(n+5))) :=
  ⟨_,.seek a.run b.plan.run,fun x =>
    Nat.add_le_add (Nat.add_le_add_right (a.le x) _) (seek_le fun _ _ => b.le _)⟩

def fold {b : A → B} {f : (A × U) × B → B} (a : Plan z K l t) (c : Cell z K b m)
    (step : Cell z K f n) :
    Plan z K (fun x => (l x).foldr (fun i s => f ((x,i),s)) (b x))
      (fun x => t x + m + 2 + (1 + (l x).length*(n+5))) :=
  ⟨_,.fold a.run c.plan.run step.plan.run,fun x =>
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (a.le x) (c.le x)) _)
      (fold_le fun _ _ _ => step.le _)⟩

def scatter {b : A → B} {i : A × U → ℕ} {f : (A × U) × B → B}
    (a : Plan z K l t) (base : Cell z K b n) (key : Cell z K i m) (step : Cell z K f j) :
    Plan z K (fun x => Code.scatter (fun y => i (x,y)) (fun y s => f ((x,y),s)) (b x) (l x))
      (fun x => t x + n + 2 + ((4 + (l x).length*(m+6)) +
        (4 + (Bins.peak (fun y => i (x,y)) (l x)+1)*5) + (1+(l x).length*(m+j+8)))) :=
  ⟨_,.scatter a.run base.plan.run key.plan.run step.plan.run,fun x =>
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (a.le x) (base.le x)) _)
      (scatter_le (fun _ => key.le _) (fun _ _ => step.le _))⟩

end FastLDMI.HI.Code.Plan
