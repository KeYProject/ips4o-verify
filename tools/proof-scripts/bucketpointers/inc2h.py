BA1='rule Definition_axiom_for_isBlockAligned_in_de_wiesler_Buffers on="de.wiesler.Buffers::isBlockAligned(256 + self.nextWriteOf(bucket))";'
BA2='rule Definition_axiom_for_isBlockAligned_in_de_wiesler_Buffers on="de.wiesler.Buffers::isBlockAligned(self.nextWriteOf(bucket))";'
def D(m): return f'rule Definition_axiom_for_{m}_in_de_wiesler_BucketPointers on="self.{m}(bucket)" occ=0;'
def S(m): return f'rule Definition_axiom_for_{m}_in_de_wiesler_BucketPointers on="de.wiesler.BucketPointers::{m}(store(?, ?, ?, ?), self, bucket)";'
