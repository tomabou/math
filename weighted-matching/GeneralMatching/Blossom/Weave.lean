import GeneralMatching.Blossom.Sides

/-! 道を一度走査して、交互森または未到達の対を表すラベルを作る。 -/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}

abbrev Patch := List (ℕ × Label)
abbrev Loom := Bool × Port × Patch

def stamp (live even : Bool) (prev next : Port) : Label :=
  if live then (if even then fork prev.2 next.2 else out prev.1)
  else waitFor (if even then next.2 else prev.2)

def spool (live : Bool) (z : Loom) (a : Port) : Loom :=
  (!z.1,a,(a.1,stamp live z.1 z.2.1 a)::z.2.2)

def weave (live even : Bool) (v : Port) (p : Ports) :=
  ((p.foldl (spool live) (even,v,[])).2.2).reverse

def strandLabels (e b f : ℕ) (p q : Ports) :=
  weave true true (0,e) (p++[(b,f)]) ++ weave false true (0,0) q

def Written (s : Paint) (l : Patch) := ∀ i z, (i,z) ∈ l → s i = z

variable {p q : Ports} {a' b' : Bool} {v' : Port}

theorem spool_extra (p : Ports) (v : Port) (a b : Bool) (l : Patch) :
    (p.foldl (spool a) (b,v,l)).2.2 = (p.foldl (spool a) (b,v,[])).2.2 ++ l := by
  induction p generalizing v b l with
  | nil => rfl
  | cons x p ih =>
    rw [List.foldl_cons,List.foldl_cons]
    simp only [spool]
    rw [ih,ih _ _ [(x.1,stamp a b v x)],List.append_assoc,List.singleton_append]

@[simp] theorem weave_nil (a b : Bool) (v : Port) : weave a b v [] = [] := rfl

theorem weave_cons (a b : Bool) (v w : Port) (p : Ports) :
    weave a b v (w::p) = (w.1,stamp a b v w)::weave a (!b) w p := by
  unfold weave; rw [List.foldl_cons]; simp only [spool]
  rw [spool_extra,List.reverse_append,List.reverse_singleton,List.singleton_append]

theorem weave_keys (a b : Bool) (v : Port) (p : Ports) :
    (weave a b v p).map Prod.fst = verts p := by
  induction p generalizing v b with
  | nil => rfl
  | cons w p ih =>
    rw [weave_cons,List.map_cons,ih]; rfl

theorem strand_keys (e b f : ℕ) (p q : Ports) :
    (strandLabels e b f p q).map Prod.fst = verts p ++ b::verts q := by
  rw [strandLabels,List.map_append,weave_keys,weave_keys,verts_append,List.append_assoc]; rfl

theorem Detour.catalog (h : Detour B S i b p q) (e f : ℕ) :
    ((strandLabels e b f p q).map Prod.fst).Nodup ∧
    ((strandLabels e b f p q).map Prod.fst).toFinset = S := by
  rw [strand_keys]
  have eq : (verts p ++ b::verts q).toFinset = S := by
    rw [List.toFinset_append,List.toFinset_cons,← h.cover]
    ext; simp
  refine ⟨?_,eq⟩
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=((verts p ++ b::verts q) : Multiset ℕ))).mp
  change (verts p ++ b::verts q).toFinset.card = (verts p ++ b::verts q).length
  rw [eq,h.length,List.length_append,List.length_cons,verts_length,verts_length]; omega

theorem Written.cons {l : Patch} {r : Label} (h : Written s ((i,r)::l)) :
    s i = r ∧ Written s l :=
  ⟨h i r List.mem_cons_self,fun a b m => h a b (List.mem_cons_of_mem _ m)⟩

theorem Written.append {l m : Patch} (h : Written s (l++m)) :
    Written s l ∧ Written s m :=
  ⟨fun i a w => h i a (List.mem_append_left _ w),fun i a w => h i a (List.mem_append_right _ w)⟩

theorem Written.head (h : Written s (weave a' b' v' ((i,e)::p))) :
    s i = stamp a' b' v' (i,e) ∧ Written s (weave a' (!b') (i,e) p) := by
  rw [weave_cons] at h; exact h.cons

end
end GM.Search

