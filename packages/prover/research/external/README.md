# Reproduce the external study

Use Python 3.12. To compile only, install Lark 1.3.1 and run `python study.py`. The grammar, compiler and baseline dictionaries in frozen are byte copies of the pilot. Checksums are enforced. The wrapper supplies additional vocabulary, loads corpus.txt and writes the contracts and inventory. No sentence is extracted automatically from a publication.

For the full run use the [pinned repository](https://github.com/levilucio/dsltrans-verification/tree/5e7ae3ac79131370857f0e4ca246ae114f9d367f). Run from this extracted directory with assertions enabled.

~~~sh
python -m pip install -r frozen/requirements.txt
python study.py --repo /path/to/dsltrans-verification
python publish.py
~~~

The last step rebuilds the Markdown and offline review page. The full run replaces all result files. Compilation alone leaves the archived verifier and comparison results unchanged. The source checkout is read only.

- sources.json and corpus.txt give links, locations, paraphrases, assessments and readings. The first letter of an ID selects the source. Lines following each record are conjoined.
- results/inventory.csv gives the same inventory for spreadsheets. results/dictionaries.json records the effective study dictionaries. No vocabulary is needed for J, which has no accepted reading.
- results/patterns.json stores the intermediate contracts. In a name such as ExternalP3S2C1, P3 identifies the obligation, S2 its second sentence and C1 the first contract of that sentence.
- results/F.dslt and S.dslt are additional properties for persons_concrete.dslt and simplepdl2tina_concrete.dslt. P, G and R have deliberately reduced schemas and empty transformation bodies, used for parsing and concrete pattern evaluation only. Never run these empty bodies as implementations of the publications.
- results/verifier.csv reports universal verifier outcomes on the two repository examples. results/fixtures.csv records independent concrete executions of those variants. Only the SimplePDL fixtures pass through the finite-domain certificate validator. The Persons fixtures are constructed by hand because roleTag has an unrestricted string type.
- results/comparisons.csv records Boolean judgments over selected projections. A blank refined column means no revised formula was tested. The oracle is separately coded in study.py by the same analyst. The G1-fixed candidate uses the non-loop clause alone. results/alternative.txt is an additional S2 negative control outside the 23 study contracts.
- The HTML review tool runs locally. Each reviewer should open a fresh copy, consult the linked original, record a reading before revealing the analysis and export their responses before closing. Responses stay in memory until downloaded. Independent reviewers have not yet taken part.
