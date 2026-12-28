import GMP.Near.Archive.Build

/-!
# Semantic interface of a built sheet
-/

namespace GMP.Near.Archive

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Codec GMP.Near.Visit GMP.Near.Route
open GMP.Near.Sample GMP.Reduction.ArrayCode

def chart (c : Config) (y : Data) : Frame :=
  ((c.N,c.D,c.H),c.s,y.2.1.1,y.2.1.2.2.1,y.2.1.2.2.2,y.2.2.1)

def book (k : ℕ) (y : Data) (i r : ℕ) : Book :=
  (r,marks k y.1.1 i,i*width k,y.2.2.2)

def entry {k : ℕ} (s : Input k) (y : Data) (i : ℕ) : Codec.Entry k :=
  (book k y i (clip s i).1,(clip s i).2)

def archiveSize (R M k G : ℕ) := slots R (M*arity k) G + 1

structure Stored {k : ℕ} (s : Input k) (f : Bool) (y : Data) : Prop where
  input : ValidInput s
  tokens : Tokens s f y.1.1
  probes : Probes s y.1.1 y.1.2
  partition : Virtual.Partition s.1.s y.1.1 y.1.2 s.2.1 s.1.N s.1.K s.1.H s.1.G y.2.1
  jumps : Jump.Directory s.1.s y.2.1.1 y.2.1.2.2.1 s.1.D y.2.2.1
  lookup : Exact y.1.2.size
    (fun i => Virtual.current y.2.1.2.2.1 (Virtual.probe y.2.1.1 i)) y.2.2.2

variable {k i j : ℕ} {s : Input k} {f : Bool} {y : Data}

theorem Stored.sound (h : Stored s f y) : Typed.Sound (chart s.1 y) s.2.1 s.1.K :=
  ⟨⟨h.partition.binary,h.jumps⟩,h.input.setup.graph⟩

theorem Stored.fit (h : Stored s f y) : (chart s.1 y).H ≤ (chart s.1 y).D ^ 36 :=
  h.input.setup.fit

theorem Stored.size (h : Stored s f y) :
    (chart s.1 y).a.size = archiveSize s.2.1 s.2.2.size k s.1.G := by
  change y.2.1.1.size = _
  rw [h.partition.size,h.tokens.size]
  rfl

theorem Stored.occupied (h : Stored s f y) : s.2.1 < (chart s.1 y).a.size := by
  rw [h.size,archiveSize,slots]
  omega

theorem Stored.loaded (h : Stored s f y) (hi : i < s.2.2.size) :
    Loaded (chart s.1 y) s.2.1 f (entry s y i) := by
  have clipOK := h.input.clips _ hi
  refine ⟨⟨arity_pos _,clipOK.1,fun _ => h.tokens.rank h.input hi,?_⟩,clipOK.2,?_⟩
  · intro j hj
    have lt : i*width k+j < y.1.2.size :=
      (pack_lt hi (show j < width k from hj)).trans_eq h.probes.size.symm
    have p := h.partition.trace.lookup lt
    rw [h.probes.entry _ hi _ hj] at p
    simp only [entry,book,answer,h.lookup.cell _ lt,Option.getD_some]
    exact p
  intro j hj
  simp only [entry,book,atRank,marks,h.tokens.entry _ hi _ hj]
  rfl

theorem Stored.few (h : Stored s f y) {q : Code}
    (good : Good (chart s.1 y) q) (term : q.2.1 = 1) :
    Few y.1.1 (name (chart s.1 y) q) (zone (chart s.1 y) q) (s.1.G+s.1.G) := by
  cases good with
  | @term u d live big =>
    rw [show zone (chart s.1 y) (Route.term u d) =
        Search.Geometry.region s.1.s (Virtual.terminal s.1.s y.2.1.1 y.2.1.2.2.2 u d) from
      funext fun i => propext (term_iff ..)]
    exact h.partition.few live big d
  | full _ | band _ | spine _ _ | relay _ =>
    simp [Route.full,Route.band,Route.spine,Route.relay] at term

end GMP.Near.Archive
