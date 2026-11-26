paper := three-node-denominator-test
texflags := -interaction=nonstopmode -halt-on-error -file-line-error -output-directory=build

.PHONY: pdf
pdf: output/pdf/$(paper).pdf

output/pdf/$(paper).pdf: paper/$(paper).tex Makefile
	mkdir -p build output/pdf
	pdflatex $(texflags) $<
	pdflatex $(texflags) $<
	cp build/$(paper).pdf $@
