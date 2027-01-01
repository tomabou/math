import FastLDMI.Blocking.Pipe.Allowance

/-! A burst agrees exactly with the ideal stream through its next checkpoint, unless it already includes the winning message. In that case its trailing speculative messages are ignored. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

theorem Burst.align (h : Burst p L n C s us t vs zs hard b)
    (k : Row p s xs ys win a) (q : Fits win xs us) :
    (Finish xs us ys zs win ∧ a.columns ⊆ b.columns) ∨ Continue p t xs us vs ys zs win a b := by
  induction h generalizing xs ys win a with
  | stop => exact .inr ⟨[],_,_,_,rfl,rfl,rfl,(Bill.empty_join _).symm,k,q⟩
  | idle => exact .inr ⟨[],_,_,_,rfl,rfl,rfl,(Bill.empty_join _).symm,k,q⟩
  | @take C s f x us t vs zs n hard b g h ih =>
    cases k with
    | wait => have := q.empty rfl;contradiction
    | give m | hit m => rw [g] at m; contradiction
    | take m r =>
      rw [g] at m
      cases m
      obtain ⟨rfl,hfit⟩ := q.cons
      rcases ih r hfit with ⟨⟨w,⟨tail,eq⟩,out⟩,incl⟩|⟨old,rem,z,d,h₀,h₁,h₂,h₃,k,m⟩
      · exact .inl ⟨⟨w,⟨_,congrArg (List.cons _) eq⟩,out⟩,union_subset_union (Subset.refl _) incl⟩
      exact .inr ⟨_::old,rem,z,d,congrArg (List.cons _) h₀,congrArg (List.cons _) h₁,h₂,
        by rw [h₃,Bill.assoc],k,m⟩
  | @give C s r e us t vs zs n hard b g h ih =>
    cases k with
    | wait m | take m => rw [g] at m; contradiction
    | hit m j =>
      rw [g] at m
      cases m
      exact .inl ⟨⟨rfl,⟨us,rfl⟩,⟨zs,by rw [j];rfl⟩⟩,subset_union_left⟩
    | give m y =>
      rw [g] at m
      cases m
      rcases ih y q with ⟨⟨w,f,⟨tail,eq⟩⟩,incl⟩|⟨old,rem,z,d,h₀,h₁,h₂,h₃,k,m⟩
      · exact .inl ⟨⟨w,f,⟨tail,by rw [eq,List.append_assoc]⟩⟩,union_subset_union (Subset.refl _) incl⟩
      exact .inr ⟨old,rem,z,d,h₀,h₁,by rw [h₂,List.append_assoc],
        by rw [h₃,Bill.assoc],k,m⟩

end FastLDMI.Blocking.Route.Pipe.Spool
