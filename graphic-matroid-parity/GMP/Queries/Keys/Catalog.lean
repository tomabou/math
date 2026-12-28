import GMP.Queries.Keys.Inspect
import GMP.Structures.GroupBy
import Mathlib.Data.Multiset.UnionInter

/-!
# A dictionary of tagged records

The order of records inside a bucket is internal to the dictionary.
Its public interface has arbitrary deletion and an existential
witness query, both paying for scalar-cell operations.
-/

namespace GMP.Queries.Keys.Buckets

open GMP.Cost GMP.Structures GMP.Structures.Mutations

variable {k : Format}

def editItem (k : Format)
    (z : ((ℕ × ℕ) × Data) × Command (Item k)) : Run ((ℕ × ℕ) × Data) :=
  branch (ret z.2.1)
    (fun _ => frame (insert k) (z.1.1,(z.1.1,z.2.2),z.1.2))
    (fun _ => frame erase (z.1.1,z.2.2.1,z.1.2))

theorem edit_checked (k : Format) : Checked Bit (editItem k) := by
  have a := k.scalar
  change Checked Bit (editItem k)
  certify_cost [insert_checked k,erase_checked]

structure Legal (M N h : ℕ) (s : Multiset (Item k)) : Prop where
  good : ∀ x ∈ s, x.1 < M ∧ x.2.1 < N ∧ Format.Within h k x.2.2
  distinct : (s.map Prod.fst).Nodup

abbrev State := (ℕ × ℕ) × Data

def Stores (M N h : ℕ) (d : State) (s : Multiset (Item k)) :=
  d.1 = (M,h) ∧ ∃ l : List (Item k), ↑l = s ∧ ∃ cap, Spec M N h cap d.2 l

variable {M N h i : ℕ} {d : State} {s t : Multiset (Item k)}

theorem Legal.shrink (a : Legal M N h s) (le : t ≤ s) :
    Legal M N h t :=
  ⟨fun x hx => a.good x (Multiset.mem_of_le le hx),Multiset.nodup_of_le (Multiset.map_le_map le) a.distinct⟩

theorem edit_spec (M N h : ℕ) (k : Format) :
    Supports (editItem k) (Legal M N h) (Stores M N h) (price k h+1) := by
  refine ⟨fun le a => a.shrink le,?_⟩
  rintro ⟨c,d⟩ s t ⟨b,x⟩ ⟨e,l,rfl,u,v⟩ _ legal ch
  change c = (M,h) at e
  subst c
  cases b
  · change (l : Multiset _) = x ::ₘ t at ch
    obtain ⟨l,r,rfl⟩ := List.append_of_mem (Multiset.mem_coe.mp (ch ▸ Multiset.mem_cons_self _ _))
    change (l : Multiset (Item k)) + (x ::ₘ (r : Multiset (Item k))) = x ::ₘ t at ch
    rw [Multiset.add_cons,Multiset.cons_inj_right] at ch
    refine ⟨⟨rfl,l++r,ch,u,v.erase⟩,?_⟩
    change 15+1 ≤ price k h+1
    unfold price; omega
  · change t = x ::ₘ (l : Multiset _) at ch
    subst t
    have good := legal.good x (Multiset.mem_cons_self _ _)
    have fresh := legal.distinct
    rw [Multiset.map_cons,Multiset.nodup_cons] at fresh
    have a := v.insert good.1 good.2.1 (by simpa using fresh.1)
    exact ⟨⟨rfl,x::l,rfl,_,a.1⟩,by simpa [editItem,branch,ret,frame] using Nat.succ_le_succ a.2⟩

theorem Stores.query (v : Stores M N h d s) (legal : Legal M N h s)
    (tag : i < N) {x : k.Data} (q : Format.Within h k x) :
    let z := inspect k (((M,h,i),x),d.2)
    z.1.1 = d.2 ∧ Answers (fun a => (a,i,x) ∈ s) z.1.2 ∧ z.2 ≤ price k h := by
  obtain ⟨_,l,rfl,u,t⟩ := v
  exact t.inspect tag (fun y hy => (legal.good y hy).2.2) q

end GMP.Queries.Keys.Buckets
